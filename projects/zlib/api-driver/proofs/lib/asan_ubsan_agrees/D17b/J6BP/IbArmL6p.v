(* ZIB_P framework r3 (g-residue): an arm's end, or LEN's arm entered directly. On P, as in J6B, TABLE's arm falls
   through CODELENS into LEN at +0x8ec (pcb_arm LEN) without the dispatch, with s8 = 24 (mmap-port       ).
   J6B kept this definition in IbA_Cl20; here it sits in the framework, so the Tab + Cl group's tab_arm / tab_step and
   P-TOP's loop (IbLoop6p) state against one definition. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p.
Local Open Scope Z_scope.

Section ArmL.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.

  Definition ib_arm_postL {A : Type} (res : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) (M : word -> option byte)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    ib_arm_post v res M R' M' pc'
    \/ (pc' = pcb_arm LEN /\ ib_mframe v M M'
        /\ match res with
           | BOk _ _ b' => (exists I0', IBMEM v b' I0' M') /\ IBFIX v R' /\ IBVARS v (b_w b') R'
                           /\ is_mode (w_s (b_w b')) = LEN
           | BOut _ _ => False
           end).
End ArmL.
