(* ZIB_A, arm group TABLE (       ,           ; g-residue's        answer): the scratch frame of inflate_table's
   callers. On the fake path, __asan_stack_malloc_2 hands inflate_table a frame in the fake region, and the region's
   bytes, shadow and slot flag stay changed after the release (Callee6ia's post: agree_out (fake_out L ++ ..)), so
   ib_mframe cannot hold across TABLE's three calls. ib_mframeS v F is ib_mframe's statement with one more premise,
   `~ in_franges F (bv_unsigned x)`, for the runtime's scratch ranges F (the bridge's F = fake_out L). TABLE's arm
   ends in ib_arm_postLS v F: IbArmL6a.ib_arm_postL with ib_mframeS in place of ib_mframe. Every other arm's ib_mframe
   lifts to ib_mframeS by ib_mframeS_of, so the whole-call composition composes them. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbArmL6a.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section FrS.
  Variable v : ibcv.
  Variable F : franges.
  Local Abbreviation sp := (bc_sp v). Local Abbreviation ZP := (bc_ZP v).
  Local Abbreviation S := (bc_S v). Local Abbreviation CP := (bc_CP v). Local Abbreviation W := (bc_W v).
  Local Abbreviation WN := (bc_WN v). Local Abbreviation NF := (bc_NF v). Local Abbreviation CSP := (bc_CSP v).
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation CS := (bc_CSP v - IB_CSTK).

  (** ib_mframe outside the scratch ranges F *)
  Definition ib_mframeS (M M' : word -> option byte) : Prop :=
    (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word, ~ in_franges F (bv_unsigned x)
          -> ~ (FA <= bv_unsigned x < sp) -> ~ (NF + 32 <= bv_unsigned x < NF + 40)
          -> ~ (CS <= bv_unsigned x < CSP)
          -> ~ (shadow_of CS <= bv_unsigned x < shadow_of CS + Z.of_nat (nshz CS IB_CSTK))
          -> ~ (S <= bv_unsigned x < S + 7176) -> ~ (ZP <= bv_unsigned x < ZP + 56)
          -> ~ ((CP + 12 <= bv_unsigned x < CP + 36) \/ (CP + 40 <= bv_unsigned x < CP + 48))
          -> ~ (W <= bv_unsigned x < W + WN)
          -> M' x = M x).

  Lemma ib_mframeS_of : forall M M', ib_mframe v M M' -> ib_mframeS M M'.
  Proof.
    intros M M' [G E]. split; [exact G|]. intros x _ A B C D E' G' H I. exact (E x A B C D E' G' H I).
  Qed.
  Lemma ib_mframeS_refl : forall M, ib_mframeS M M.
  Proof. intros M. split; [intros x H; exact H | intros; reflexivity]. Qed.
  Lemma ib_mframeS_trans : forall M1 M2 M3, ib_mframeS M1 M2 -> ib_mframeS M2 M3 -> ib_mframeS M1 M3.
  Proof.
    intros M1 M2 M3 [G1 E1] [G2 E2]. split; [intros x H; exact (G2 x (G1 x H))|].
    intros x Z A B C D E G H I. rewrite (E2 x Z A B C D E G H I). exact (E1 x Z A B C D E G H I).
  Qed.
  (* an ib_mframe step on either side of an ib_mframeS one *)
  Lemma ib_mframeS_trans_l : forall M1 M2 M3, ib_mframe v M1 M2 -> ib_mframeS M2 M3 -> ib_mframeS M1 M3.
  Proof. intros M1 M2 M3 H1 H2. exact (ib_mframeS_trans M1 M2 M3 (ib_mframeS_of M1 M2 H1) H2). Qed.
  Lemma ib_mframeS_trans_r : forall M1 M2 M3, ib_mframeS M1 M2 -> ib_mframe v M2 M3 -> ib_mframeS M1 M3.
  Proof. intros M1 M2 M3 H1 H2. exact (ib_mframeS_trans M1 M2 M3 H1 (ib_mframeS_of M2 M3 H2)). Qed.

  (** IbCtx6a.ib_arm_post and IbArmL6a.ib_arm_postL with the scratch frame *)
  Definition ib_arm_postS {A : Type} (res : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) (M : word -> option byte)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    ib_mframeS M M' /\
    match res with
    (* zlib 1.4 (unit-d           ): as IbCtx6a.ib_arm_post, with left's frame cell at the head *)
    | BOk _ _ b' => pc' = pcb_disp /\ (exists I0', IBMEM v b' I0' M') /\ IBHEAD v (b_w b') R' /\ IBVARS v (b_w b') R'
                    /\ cell s6a_segs M' (FA + 392) 8 (ir_left (w_r (b_w b')))
    (* zlib 1.4 (unit-d           , "IBFIX set"): IBFIX (s6 = strm) at the leave, as IbCtx6a.ib_arm_post *)
    | BOut _ b' => pc' = pcb_leave /\ (exists I0' p', IBMEM v (bput b' p') I0' M') /\ IBFIX v R'
                   /\ IBVARSL v (b_w b') R'
                   /\ cell s6a_segs M' (FA + 392) 8 (ir_left (w_r (b_w b')))
                   /\ getr R' 19 = zw (ir_ret (w_r (b_w b')))
                   /\ getr R' 24 = zw (if ir_ret (w_r (b_w b')) =? Z_STREAM_END then Z_BUF_ERROR
                                       else ir_ret (w_r (b_w b')))
    end.

  Definition ib_arm_postLS {A : Type} (res : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) (M : word -> option byte)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    ib_arm_postS res M R' M' pc'
    \/ (pc' = pcb_arm LEN /\ ib_mframeS M M'
        /\ match res with
           | BOk _ _ b' => (exists I0', IBMEM v b' I0' M') /\ IBFIX v R' /\ IBVARS v (b_w b') R'
                           /\ is_mode (w_s (b_w b')) = LEN
                           (* zlib 1.4 (unit-d           ): as IbArmL6a.ib_arm_postL at 1.4 *)
                           /\ (getr R' 20 = zw (Z.shiftr (bc_S v + 108) 3) /\ getr R' 26 = zw AddrA.f_ib_in)
                           /\ cell s6a_segs M' (fa_of (bc_sp v) + 392) 8 (ir_left (w_r (b_w b')))
           | BOut _ _ => False
           end).

  Lemma ib_arm_postS_of : forall {A : Type} (res : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) M R' M' pc',
    ib_arm_post v res M R' M' pc' -> ib_arm_postS res M R' M' pc'.
  Proof.
    intros A res M R' M' pc' [MF H]. split; [exact (ib_mframeS_of M M' MF) | exact H].
  Qed.
  Lemma ib_arm_postLS_of : forall {A : Type} (res : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) M R' M' pc',
    ib_arm_postL v res M R' M' pc' -> ib_arm_postLS res M R' M' pc'.
  Proof.
    intros A res M R' M' pc' [H | (Epc & MF & H)].
    - left. exact (ib_arm_postS_of res M R' M' pc' H).
    - right. split; [exact Epc|]. split; [exact (ib_mframeS_of M M' MF) | exact H].
  Qed.
  (* an ib_mframe step before an end *)
  Lemma ib_arm_postS_pre : forall {A : Type} (res : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) M0 M R' M' pc',
    ib_mframe v M0 M -> ib_arm_postS res M R' M' pc' -> ib_arm_postS res M0 R' M' pc'.
  Proof.
    intros A res M0 M R' M' pc' MF0 [MF H]. split; [exact (ib_mframeS_trans_l M0 M M' MF0 MF) | exact H].
  Qed.
  Lemma ib_arm_postSS_pre : forall {A : Type} (res : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) M0 M R' M' pc',
    ib_mframeS M0 M -> ib_arm_postS res M R' M' pc' -> ib_arm_postS res M0 R' M' pc'.
  Proof.
    intros A res M0 M R' M' pc' MF0 [MF H]. split; [exact (ib_mframeS_trans M0 M M' MF0 MF) | exact H].
  Qed.
End FrS.
End FXG.
