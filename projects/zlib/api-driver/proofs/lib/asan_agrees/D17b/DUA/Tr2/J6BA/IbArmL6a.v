(* ZIB_A (g-residue,           , for        's TABLE arm): ib_arm_postL on the dsl ASan image (the twin of
   J6BP/IbArmL6p): an arm's end is ib_arm_post's, or LEN's arm entry pcb_arm LEN reached without the dispatch (TABLE
   with both tables built). LEN's entry is what IbA_LenSym5a.ls_first / IbA_Lena.len_slow_armA and the fast path's
   walks read: IBMEM, IBFIX, IBVARS, mode = LEN, s9 = (S + 108) >> 3, and left in frame 400. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section ArmL.
  Variable v : ibcv.

  Definition ib_arm_postL {A : Type} (res : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) (M : word -> option byte)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    ib_arm_post v res M R' M' pc'
    \/ (pc' = pcb_arm LEN /\ ib_mframe v M M'
        /\ match res with
           | BOk _ _ b' => (exists I0', IBMEM v b' I0' M') /\ IBFIX v R' /\ IBVARS v (b_w b') R'
                           /\ is_mode (w_s (b_w b')) = LEN
                           (* zlib 1.4 (unit-d           ): at LEN's entry x20 = s4 = (S + 108) >> 3 (TABLE's
                              fall-through reloads it from frame 240 at + 0x14d0) and x26 = s10 = the in() pointer;
                              left in the frame at FA + 392. At 1.3.1: x26 = (S + 108) >> 3, left at FA + 400 *)
                           /\ (getr R' 20 = zw (Z.shiftr (bc_S v + 108) 3) /\ getr R' 26 = zw AddrA.f_ib_in)
                           /\ cell s6a_segs M' (fa_of (bc_sp v) + 392) 8 (ir_left (w_r (b_w b')))
           | BOut _ _ => False
           end).
End ArmL.
End FXG.
