(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                   (md5         ) with the patch list                             (5 patches). The STORED copy loop composed over the both steps. ibmem_unput is RE-STATED (the both IBMEM holds put's frame cell exactly, so the template's form does not hold: here it is the store of the state's put to frame 328). sto_end_step is RE-STATED: it starts at the end's second entry sto_Z2 (IbA_Sto4a.sto_end2: put to frame 328, left to frame 376, the mode) and gains the premises x12 = W + put and x28 = 2. bput_bput_id, ibmem_modest and sto_loop keep their statements. The header's words on frame 288 and + 0xa58 are the template's and STALE. *)
(* ZIB_A, arm group Stored (g-residue,           ): the STORED copy loop over the walk's relation on the dsl ASan image
   (the twin of                           ): from the loop head +0x77c, PULL (IbA_Sto7a), ROOM (IbA_Sto8a) and the copy
   (IbA_Sto9a) each trip, by induction on the length, to inf_leave on BOut, or at length 0 to the end +0xa58: put back
   to frame 288 (IbMem6a.ibmem_put, from the state with frame 288's put), mode = TYPE, hold = bits = 0, the dispatch. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMcF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbWin6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto9a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r) by reflexivity
  | H : forall q, getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r)
  end.
Local Ltac pickr k :=
  lazymatch k with
  | 0 => left | 1 => right; left | 2 => right; right; left | 3 => do 3 right; left | 4 => do 4 right; left
  | 5 => do 5 right; left | 6 => do 6 right; left | 7 => do 7 right
  end.
Local Ltac mfr k :=
  apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; [lia | lia | intros ? ?; pickr k; lia].

(* frame 288's put written back over the state with an older one *)
Lemma bput_bput_id : forall (b : ibst) (p0 : Z), bput (bput b p0) (ir_put (w_r (b_w b))) = b.
Proof. intros [[s c [nx hv pt lf hd bt i o rt]] bi bo] p0. reflexivity. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* BOTH (b3): IBMEM's bm_put is the frame cell FA + 328 (IbCtx6a), so the template's `ibmem_unput` (IBMEM up to
   put) does not hold here. RE-STATED: the store of the state's put to its frame cell brings IBMEM back from the
   state with an older put (IbMem6a.ibmem_put over bput_bput_id). The end's first store is that one. *)
Lemma ibmem_unput : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv) (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (p0 I0 : Z) (M : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bput b p0) I0 M -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 63 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v) + 328)) (Z_to_le_bytes 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))))).
Proof using.
  intros v b p0 I0 M C HM Hp.
  pose proof (ibmem_put v (bput b p0) I0 M (ir_put (w_r (b_w b))) C HM Hp) as H.
  rewrite bput_bput_id in H. exact H.
Qed.

Section Mode.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Local Abbreviation S := (bc_S v).

  (** a store of a mode other than LEN into state+8: IBMEM for the model state with that mode *)
  Lemma ibmem_modest : forall (b : ibst) (I0 : Z) (M : word -> option byte) (md : Z),
    IBMEM v b I0 M -> md <> LEN ->
    IBMEM v (bset_w b (wset_s (b_w b) (iset_mode (w_s (b_w b)) md))) I0 (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 md)).
  Proof using C.
    intros b I0 M md HM Hmd.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_d_SW v C) as DSW. pose proof (bx_d_ZS v C) as DZS.
    set (M' := wbytes M (zw (S + 8)) (Z_to_le_bytes 4 md)).
    apply (ibmem_sstore v b _ I0 M M' C HM (fun x Hx => wbytes_grows _ _ _ x Hx)).
    - intros x Hx _. subst M'. apply wbytes_inside; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
        lia.
    - cbn [w_s wset_s]. pose proof (ibmem_sf v b I0 M HM) as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
      unfold ib_sfields. cbn [iset_mode is_mode is_last is_wsize is_whave is_window].
      split; [subst M'; apply cell_write_same; lia|].
      split; [subst M'; apply cell_write_other; [exact Slast | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia|].
      split; [subst M'; apply cell_write_other; [exact Sws | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia|].
      split; [subst M'; apply cell_write_other; [exact Swh | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia|].
      split; [subst M'; apply cell_write_other; [exact Swp | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia|].
      split; [subst M'; apply cells_write_other; [exact Swin | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia|].
      split; [intros Hd; exfalso; exact (Hmd Hd)|].
      apply (ibarrs_same v (w_s (b_w b))); [reflexivity .. |].
      subst M'. apply ibarrs_wbytes; [lia | lia | lia | rewrite length_Z_to_le_bytes; cbn; lia
                                     | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia
                                     | exact Sarrs].
    - destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _). exists ma.
      subst M'. apply cell_write_other; [exact Cm | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.
End Mode.

Section Loop.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Hypothesis AMEMCPY : asan_memcpy_run6aM.
  Local Abbreviation sp := (bc_sp v).
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).
  Local Abbreviation CP := (bc_CP v).
  Local Abbreviation W := (bc_W v).

  (** BOTH (b3): the end from its SECOND entry (+ 0xc58, IbA_Sto4a.sto_end2), as the copy loop reaches it: the new
      put (a2) to its frame cell 328, left (s5) to frame 376, mode = TYPE, hold = bits = 0, the dispatch. The end
      never writes t3: the head's t3 = 2 is a premise (the copy step hands it on) *)
  Lemma sto_end_step : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (p0 I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bput b p0) I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto7a.STOREGS v b R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = 0 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 63 ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto4a.sto_Z2) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_arm_post v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOk bool true (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE)))) M R' M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp.
  Proof using C FP.
    intros b p0 I0 R M HM HF HR G12 G28 Hhd Hbt Hp Hlf.
    pose proof HR as (G19 & G24 & G21 & G20 & G18 & G17).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (W47 : W + bc_WN v <= 2 ^ 47).
    { pose proof (bx_am v C) as (_ & _ & _ & _ & _ & _ & Am_W & _). clear - Am_W CW1.
      unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia. }
    assert (DS : S + 7176 <= FA \/ FA + 504 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (sp - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (sp - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (AmF : amem_rng FA 504) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    assert (HP63 : 0 <= W + ir_put (w_r (b_w b)) < 2 ^ 63) by lia.
    destruct (sto_end2 RNG M R FA S (W + ir_put (w_r (b_w b))) (ir_left (w_r (b_w b))) F9 G12 G21
                ltac:(lia) ltac:(lia) CS3 HP63 ltac:(lia) DS Am_S AmF
                ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                ltac:(apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia])
                ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
      as (R1 & MS & R1_25 & R1_21 & FR1).
    pose proof (ibmem_unput v b p0 I0 M C HM HP63) as HM1.
    pose proof (ibmem_f400 v _ _ _ (ir_left (w_r (b_w b))) C HM1) as HM2.
    pose proof (ibmem_modest v C b I0 _ TYPE HM2 ltac:(unfold TYPE, LEN; lia)) as HMm.
    exists R1. eexists. split; [exact MS|].
    unfold ib_arm_post. cbn [b_w bset_w].
    split; [eapply (ib_mframe_trans v); [|mfr 3]; eapply (ib_mframe_trans v); [|mfr 0]; mfr 0|].
    split; [reflexivity|].
    split; [exists I0; exact HMm|].
    split.
    { unfold IBHEAD. cbn [w_r wset_s]. split.
      { unfold IBFIX. split; [keepr; exact F2|]. split; [keepr; exact F8|]. split; [keepr; exact F9|].
        split; [keepr; exact F23|]. split; [keepr; exact F3 | keepr; exact F4]. }
      split; [keepr; exact G17 | keepr; exact G28]. }
    split.
    { unfold IBVARS. cbv zeta. cbn [w_r wset_s]. rewrite Hhd, Hbt.
      split; [exact R1_25|]. split; [exact R1_21 | keepr; exact G24]. }
    cbn [w_r wset_s].
    apply cell_write_other; [apply cell_write_same; lia | ..]; rewrite ?length_Z_to_le_bytes; first [lia | cbn; lia].
  Qed.

  (** the loop, by induction on a bound of the length *)
  Lemma sto_loop : forall (n : nat) (F : Z) (b : ibst) (p0 I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v (bput b p0) I0 M -> IBFIXL v R -> STOREGS v b R ->
    cell s6a_segs M (S + 108) 4 (is_length (w_s (b_w b))) -> SI v b ->
    is_length (w_s (b_w b)) <= Z.of_nat n -> Z.of_nat n < F ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw sto_C) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_arm_post v (sto_fin (bwhile F sto_cond sto_body b)) M R' M' pc'.
  Proof using AMEMCPY C FP.
    induction n as [|n IH]; intros F b p0 I0 R M HM HF HR Clen HS Hn HFn.
    { exfalso. destruct HS as (S1 & _). lia. }
    pose proof HS as HS'.
    destruct HS' as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13 & S14 & S15 & S16 & S17 & S18).
    rewrite (bwhile_trip F b ltac:(lia) ltac:(lia)), sto_body_eq.
    destruct (sto_pull_step v C RNG FP b p0 I0 R M HM HF HR Clen S15 ltac:(lia) ltac:(lia))
      as (R1 & M1 & pc1 & MS1 & MF1 & P1).
    destruct (PULL ZArmsGen.ib_in b) as [[] b1 | b1] eqn:EP; cbv beta iota.
    2:{ destruct P1 as (-> & HM1 & HF1 & HV1 & C400 & R1_22 & R1_19).
        exists R1, M1, pcb_leave. split; [exact MS1|].
        unfold ib_arm_post, sto_fin. split; [exact MF1|]. split; [reflexivity|].
        exact (conj HM1 (conj HF1 (conj HV1 (conj C400 (conj R1_22 R1_19))))). }
    destruct P1 as (-> & (I1 & HM1) & HF1 & HR1 & Clen1 & Hh1 & _).
    pose proof (si_pull v b b1 HS EP) as HS1. destruct (pull_keeps b b1 EP) as (Ks1 & Kp1 & Kl1).
    pose proof HS1 as HS1'.
    destruct HS1' as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13 & T14 & T15 & T16 & T17 & T18).
    destruct (sto_room_step v C RNG FP b1 p0 I1 R1 M1 HM1 HF1 HR1 Clen1 T1 ltac:(lia) T7 T6 T8 T9 T10 T12 T16
                ltac:(unfold DslZlib.IB_OUT_MAX in *; lia) T18)
      as (R2 & M2 & pc2 & MS2 & MF2 & P2).
    destruct (ROOM ZArmsGen.ib_out b1) as [[] b2 | b2] eqn:ER; cbv beta iota.
    2:{ destruct P2 as (-> & HM2 & HF2 & HV2 & C400 & R2_22 & R2_19).
        exists R2, M2, pcb_leave. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        unfold ib_arm_post, sto_fin. split; [exact (ib_mframe_trans v _ _ _ MF1 MF2)|]. split; [reflexivity|].
        exact (conj HM2 (conj HF2 (conj HV2 (conj C400 (conj R2_22 R2_19))))). }
    destruct P2 as (-> & (I2 & HM2) & HF2 & HR2 & Clen2 & Hl2).
    pose proof (si_room v b1 b2 HS1 ER) as HS2. destruct (room_keeps b1 b2 ER) as (Kl2 & Kh2).
    pose proof HS2 as HS2'.
    destruct HS2' as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11 & U12 & U13 & U14 & U15 & U16 & U17 & U18).
    destruct (sto_copy_step v C RNG FP AMEMCPY b2 p0 I2 R2 M2 HM2 HF2 HR2 Clen2 U1 ltac:(rewrite Kh2; lia) Hl2 U6
                ltac:(lia) ltac:(lia) U13)
      as (R3 & M3 & pc3 & MS3 & MF3 & HM3 & HF3 & HR3 & G12_3 & G28_3 & Clen3 & [(Hne & ->) | (Hz & ->)]).
    - pose proof (si_copy v b2 HS2 ltac:(rewrite Kh2; lia) Hl2 Hne) as HS3.
      assert (Hlt : is_length (w_s (stored_copy (b_w b2))) < is_length (w_s (b_w b2))).
      { unfold stored_copy. cbn [w_s iset_length is_length]. rewrite wrap32_id by lia. lia. }
      destruct (IH (F - 1) (bset_w b2 (stored_copy (b_w b2))) p0 I2 R3 M3 HM3 HF3 HR3 Clen3 HS3
                  ltac:(cbn [b_w bset_w]; rewrite Kl2, Ks1 in *; lia) ltac:(lia))
        as (R' & M' & pc' & MS' & POST).
      exists R', M', pc'.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2
                       (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS')))|].
      unfold ib_arm_post in POST |- *. destruct POST as (MF' & POST). split; [|exact POST].
      exact (ib_mframe_trans v _ _ _ MF1 (ib_mframe_trans v _ _ _ MF2 (ib_mframe_trans v _ _ _ MF3 MF'))).
    - rewrite (bwhile_done (F - 1) (bset_w b2 (stored_copy (b_w b2))) Hz).
      destruct (sto_end_step (bset_w b2 (stored_copy (b_w b2))) p0 I2 R3 M3 HM3 HF3 HR3 G12_3 G28_3
                  ltac:(cbn [b_w bset_w stored_copy w_r irset_left irset_put irset_have irset_next ir_hold]; exact U3)
                  ltac:(cbn [b_w bset_w stored_copy w_r irset_left irset_put irset_have irset_next ir_bits]; exact U4)
                  ltac:(cbn [b_w bset_w stored_copy w_r irset_left irset_put irset_have irset_next ir_put];
                        cbv zeta; lia)
                  ltac:(cbn [b_w bset_w stored_copy w_r irset_left irset_put irset_have irset_next ir_left];
                        cbv zeta; rewrite ?wrap32_id by lia; lia))
        as (R4 & M4 & MS4 & POST).
      exists R4, M4, pcb_disp.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2
                       (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4)))|].
      unfold ib_arm_post in POST |- *. destruct POST as (MF4 & POST). split; [|exact POST].
      exact (ib_mframe_trans v _ _ _ MF1 (ib_mframe_trans v _ _ _ MF2 (ib_mframe_trans v _ _ _ MF3 MF4))).
  Qed.
End Loop.
End FXG.
