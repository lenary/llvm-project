// RUN: llvm-tblgen -gen-subtarget -I %p/../../include %s -o - 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not=SubtargetFeatureKVStorage

// Verify that SubtargetTunable records emit macro calls and their own
// key/description table without feature values or implied feature masks.

include "llvm/Target/Target.td"

def MyTarget : Target;

def TuneZ : SubtargetTunable<"zulu", IntegerTunable, "Z", "Z Description">;
def TuneA : SubtargetTunable<"alpha", IntegerTunable, "A", "A Description">;

// CHECK:      enum SubtargetTunableKeys : unsigned {
// CHECK-NEXT:   TuneA = 0,
// CHECK-NEXT:   TuneZ = 1,
// CHECK-NEXT: };

// CHECK:      #ifdef GET_SUBTARGET_TUNABLE_MACRO
// CHECK-EMPTY:
// CHECK-NEXT: GET_SUBTARGET_TUNABLE_MACRO(A, int64_t, ( {} ), a)
// CHECK-NEXT: GET_SUBTARGET_TUNABLE_MACRO(Z, int64_t, ( {} ), z)
// CHECK-EMPTY:
// CHECK-NEXT: #undef GET_SUBTARGET_TUNABLE_MACRO
// CHECK-NEXT: #endif // GET_SUBTARGET_TUNABLE_MACRO

// CHECK:      // Sorted (by key) array of values for CPU tunables.
// CHECK-NEXT: extern const llvm::SubtargetTunableKVStorage< 2, {{[0-9]+}}> MyTargetTunableKVStorage = {
// CHECK-NEXT:   {
// CHECK-NEXT:     { sizeof(SubtargetTunableKV) * 2 + 1, sizeof(SubtargetTunableKV) * 2 + 7, MyTarget::TuneA },
// CHECK-NEXT:     { sizeof(SubtargetTunableKV) * 1 + 21, sizeof(SubtargetTunableKV) * 1 + 26, MyTarget::TuneZ },
// CHECK-NEXT:   },
// CHECK-NEXT:     "\000alpha\000A Description\000zulu\000Z Description\000"};

// CHECK: MyTargetGenMCSubtargetInfo(TT, CPU, TuneCPU, FS, TS, StringTable(MyTargetSubTypeKVStorage.Strings), {}, MyTargetTunableKVStorage.Tunables,
// CHECK: TargetSubtargetInfo(TT, CPU, TuneCPU, FS, TS, StringTable(MyTargetSubTypeKVStorage.Strings), {}, ArrayRef(MyTargetTunableKVStorage.Tunables),
