(** * GzI.GiInit2J — inflateInit2_'s call contract on gzio_fuzzer's plain image, with the block's other bytes
(* reloc_lits: moved to the unpatched link (             ) *)
      (H1d D1p, plain;        , 2026-11-02; gzio row 1 at alloc_forced_cfg)

    [GzI.IBridge.iinit2_spec_ok] proves inflateInit2_(strm, 31)'s contract at the light representation: the cells
    inflateReset2 writes ([IInstance.zri]).  The block's other 6992 bytes (the lens / work / codes arrays, which
    inflateReset2 leaves alone) are malloc's and stay as they were; the light post forgets them.  [gi2_callJ] is the
    same contract (the light model action [IInstance.gi_init2_of]: malloc(7176) at zlib 1.4, then the block or Z_MEM_ERROR)
    with those bytes kept, readable and writable, so that a full representation of the state whose arrays hold the
    block's junk (srep_inf's twin form) reads them out of the post. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require InitMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit GiReset2 GiInit2 GiEnd GiCalls IInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IBridge.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadCalls.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac gj_disj := cbn [disjoint_from cells_size csize Nat.add fst snd]; repeat split; try exact I; lia.

(** [IBridge.ib_recast] with the block's middle 6992 bytes (lens / work / codes) kept as one cell. *)
Lemma gj_recast : forall m A (junk : list byte),
  rw_cells psegs m A [CB (Z.to_nat 7160) junk] ->
  exists v0 v8 v12 v16 v20 v24 v32 v40 v48 v56 v60 v64 v72 v80 v88 v92 v96 v100 v104 v112 v120 v124 v128 v132 v136 v140 v144
         vT vwas padT jm,
    rw_cells psegs m A (gi_rawA v0 v8 v12 v16 v20 v24 v32 v40 v48 v56 v60 v64 v72 v80 v88 v92 v96 v100 v104 v112 v120 v124 v128 v132 v136 v140 v144)
    /\ rw_cells psegs m (A + 152) [CB 6992 jm]
    /\ rw_cells psegs m (A + 7144) [C8 vT; C4 vwas; CB 4 padT].
Proof.
  intros m A junk H.
  apply (rw_cells_split_CB psegs m A [] (Z.to_nat 7160) junk []
           [8;4;4;4;4;8;8;8;8;4;4;8;8;8;4;4;4;4;8;8;4;4;4;4;4;4;8;6992;8;4;4]%nat) in H; [|reflexivity].
  cbn [app mk_CB_cells] in H.
  cb_conv H 0%nat. cb_conv H 1%nat. cb_conv H 2%nat. cb_conv H 3%nat. cb_conv H 4%nat. cb_conv H 5%nat. cb_conv H 6%nat.
  cb_conv H 7%nat. cb_conv H 8%nat. cb_conv H 9%nat. cb_conv H 10%nat. cb_conv H 11%nat. cb_conv H 12%nat. cb_conv H 13%nat.
  cb_conv H 14%nat. cb_conv H 15%nat. cb_conv H 16%nat. cb_conv H 17%nat. cb_conv H 18%nat. cb_conv H 19%nat. cb_conv H 20%nat.
  cb_conv H 21%nat. cb_conv H 22%nat. cb_conv H 23%nat. cb_conv H 24%nat. cb_conv H 25%nat. cb_conv H 26%nat.
  cb_conv H 28%nat. cb_conv H 29%nat.
  rewrite <- (cfirstn_cskipn 27) in H. apply IBridge.ib_rw_cells_app in H. destruct H as [H1 H2]. cbv [cfirstn cskipn] in H1, H2.
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H2.
  rewrite <- (cfirstn_cskipn 1) in H2. apply IBridge.ib_rw_cells_app in H2. destruct H2 as [H2 H3]. cbv [cfirstn cskipn] in H2, H3.
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H3.
  replace (A + 152 + 6992) with (A + 7144) in H3 by lia.
  do 31 eexists. split; [unfold gi_rawA; exact H1| split; [exact H2| exact H3]].
Qed.

Section Init2J.
Context {St ptr DS IS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable init2_stack : Z.
Hypothesis MALLOC : malloc_spec psegs gops gzio_callee_pc cstack_of addr env frame.
Hypothesis L_mi : law_mem_inv psegs env.
Hypothesis L_stk : law_stk psegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_perm : law_perm env.
Hypothesis L_own : law_own_write psegs addr env frame.
Hypothesis L_push : law_push psegs addr env.
Hypothesis L_pop : law_pop psegs env.
Hypothesis L_trans : law_frame_trans frame.
Hypothesis L_mono : law_frame_mono frame.
Hypothesis L_above : law_frame_above frame.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_img : law_heap_img addr env 0x10000 0x5f000.
Hypothesis L_lo : law_lo_img env 0x5f000.
Hypothesis L_sp : law_sp_bound env.
Hypothesis L_relro : law_relro env RELRO_LO RELRO_HI.
Hypothesis STK_INIT : 128 <= init2_stack /\ 32 + cstack_of CMalloc <= init2_stack.

Local Notation ib_owned_bounds := (IBridge.ib_owned_bounds addr env L_heap L_img).
Local Notation ib_kx_stack := (IBridge.ib_kx_stack addr env L_sep).

Theorem gi2_callJ : forall (O : list (ptr * Z)) (S ni ai ti no ao to : Z) (p1 p2 : list byte)
    (jmsg jstate : word) (jrest : list byte) (Kx : list (Z * Z)),
  disj_all [(S, S + ZSTREAM_SIZE)] Kx -> owned_in addr O [(S, S + ZSTREAM_SIZE)] -> 0 < S ->
  call_contract psegs env frame GZC_INFLATEINIT2_ init2_stack O (gi_init2_of (gmalloc gops)) [] Kx
    (fun r => match r with inl p => O ++ [(p, GI_STATE_SIZE)] | inr _ => O end)
    (fun _ _ m sp a0 a1 a2 a3 _ _ _ _ =>
       rw_cells psegs m S (zs_head ni ai ti no ao to p1 p2
                          ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest])
       /\ a0 = wz S /\ a1 = wz 31 /\ a2 = wz GZC_ZVERSION /\ a3 = wz ZSTREAM_SIZE /\ kx_off addr O sp Kx)
    (fun r _ m' a0' =>
       match r with
       | inl p =>
           a0' = gzw Z_OK
           /\ (exists p1' p2', rw_cells psegs m' S (zs_head ni ai 0 no ao 0 p1' p2'))
           /\ zri addr m' S p
           /\ (exists jm, rw_cells psegs m' (addr p + 168) [CB 6992 jm])
           /\ 0 < addr p /\ addr p + GI_STATE_SIZE < 2 ^ 63
           /\ Forall (fun jv => addr p + GI_STATE_SIZE <= fst jv \/ snd jv <= addr p) (fp_of addr O)
       | inr rc =>
           a0' = gzw rc /\ rc = Z_MEM_ERROR
           /\ rw_cells psegs m' S (zs_head ni ai ti no ao to p1 p2)
           /\ (exists j, rw_cells psegs m' (S + ZSTREAM_PUB) [CB 64 j])
       end).
(* 1.3.1's section set (its .aux), so the theorem keeps its arity: at 1.4 no GOT is read and L_relro is unused *)
Proof using STK_INIT L_relro L_sp L_lo L_img L_heap L_above L_mono L_trans L_pop L_push L_own L_perm L_sep L_stk L_mi
  MALLOC cstack_of.
  unfold call_contract.
  intros O S ni ai ti no ao to p1 p2 jmsg jstate jrest Kx DJ OWS S0.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
         ENV (ZS & -> & -> & -> & -> & KO) LOSP SP16 FRM.
  unfold ZSTREAM_SIZE, ZSTREAM_PUB in *.
  unfold gi_init2_of, GI_STATE_SIZE.
  destruct STK_INIT as [SI1 SI2].
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as STK. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (L_sp _ _ _ _ _ _ _ ENV) as SPB. pose proof (L_lo _ _ _ _ _ _ _ ENV) as LOI.
  destruct (ib_owned_bounds _ _ _ _ _ _ _ _ _ ENV OWS) as [S3f SLO].
  assert (E32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
  assert (SP32 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0)
    by exact (IBridge.ib_sp_mod sp 2 SP16 E32).
  (* the entry, up to malloc(7176) *)
  change (wz GZC_ZVERSION) with (wz A_ZVERSION_GZ). change (wz 112) with (wz GI_ZS_SIZE).
  change (wz GZC_INFLATEINIT2_) with (wz GI_INFLATEINIT2_).
  eapply implM_evt; [exact (gi2_to_malloc S lo ni ai ti no ao to p1 p2 jmsg jstate jrest ra sp gp tp t0 t1 t2 s0 s1 (wz 31)
                              a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                              STK ltac:(lia) ltac:(lia) ZS S0 S3f SLO ltac:(lia) MI)|].
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & FR & STK1 & ZS1
              & MU1 & WM1 & MI1).
  (* the frame pushed, the stream written: both owned writes *)
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m1).
  { eapply munch_weaken; [| exact MU1]. intros x [H1 H2].
    split; [exact H1| exact (IBridge.ib_outside_owned addr O _ x OWS H2)]. }
  destruct (L_own _ _ _ _ _ _ _ _ ENV MU1' WM1 MI1) as [_ FR01].
  pose proof (L_push c s m m1 _ sp (wz (bv_unsigned sp + -32)) tp lo ENV ltac:(rewrite E32; lia) MU1' WM1 MI1) as ENV1.
  (* malloc *)
  pose proof (MALLOC O 7176 ltac:(lia)) as MC. unfold call_contract in MC.
  eapply implM_bind.
  { change (wz GI_MALLOC) with (wz (gzio_callee_pc CMalloc)).
    eapply MC; [exact ENV1| reflexivity| rewrite E32; lia| exact SP32| exact FRM]. }
  intros r s1' ms2 HP. cbv beta. unfold gz_post in HP.
  destruct HP as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                  -> & FC2 & ENV2 & FR12 & KP12 & R2).
  rewrite ret_pc_even by (unfold PC_GI2_RET; lia).
  (* what the call leaves *)
  assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]).
  { apply (GzCall.rw_cells_agree psegs m1 m2 _ _ FR). intros x Hx.
    apply (L_above _ _ _ _ _ _ _ x FR12); [rewrite E32; cbn [cells_size csize Nat.add] in Hx; lia| exact I]. }
  assert (ZS2 : rw_cells psegs m2 S (gi_pub ni ai ti no ao to p1 p2
                                     ++ [C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest])).
  { eapply (IBridge.ib_cells_keep addr O S (S + 112)); [exact OWS| lia| | exact KP12| exact ZS1].
    unfold gi_pub. cbn [app cells_size csize Nat.add]. lia. }
  pose proof (stk_of_rw_cells psegs _ _ _ FR2) as FRstk.
  assert (STKF : stk psegs m2 (bv_unsigned (wz (bv_unsigned sp + -32))) (bv_unsigned sp)).
  { rewrite E32. destruct FRstk as (X1 & X2 & X3). split; [lia|]. split; [lia|].
    intros a Ha. apply X3. cbn [cells_size csize Nat.add]. lia. }
  pose proof (L_mono _ _ _ _ _ sp _ [] [] FR12 ltac:(rewrite E32; lia) (fun x H => H)) as Fm12.
  assert (DJs : disj_all [(lo, bv_unsigned sp)] Kx) by exact (ib_kx_stack _ _ _ _ _ _ _ Kx ENV KO).
  assert (KP01 : keeps psegs Kx m m1)
    by exact (GzCall.disj_all_keeps psegs _ Kx m m1 MU1 WM1 (IBridge.ib_disj_cons _ _ _ DJs DJ)).
  assert (KP12' : keeps psegs Kx m1 m2).
  { apply (IBridge.ib_keeps_mix addr O (bv_unsigned sp) Kx m1 m2); [| exact KP12|].
    - refine (Forall_impl _ _ KO). intros iv [H|H]; [left; exact H| right; left; exact H].
    - intros x Hx. apply (L_above _ _ _ _ _ _ _ x FR12); [rewrite E32; lia| exact I]. }
  destruct r as [p|].
  - (* a block: the state set up, its middle bytes kept *)
    cbv beta iota in ENV2, R2. destruct R2 as (Eb0 & P0 & P63 & PW & (bs & PL & PB) & DSJ). subst b0.
    cbv beta iota. apply implM_ret.
    pose proof (L_heap _ _ _ _ _ _ _ ENV2) as HB2. cbn [fp_of map fst snd] in HB2. apply Forall_cons_iff in HB2.
    destruct HB2 as [HBp _]. cbn [fst snd] in HBp.
    assert (SA : S + 112 <= addr p \/ addr p + 7176 <= S).
    { unfold owned_in in OWS. apply Forall_cons_iff in OWS. destruct OWS as [(lo' & hi' & Hin & H1 & H2) _].
      cbn [fst snd] in H1, H2. rewrite Forall_forall in DSJ. pose proof (DSJ _ Hin) as D. cbn [fst snd] in D. lia. }
    pose proof (IBridge.ib_fresh_cells m2 (addr p) bs PW PL PB) as GB.
    pose proof (L_stk _ _ _ _ _ _ _ ENV2) as STK2. rewrite E32 in STK2.
    pose proof (L_mi _ _ _ _ _ _ _ ENV2) as MI2.
    eapply evt_mono.
    { eapply (gi2_block S (addr p) lo ni ai ti no ao to p1 p2 jstate jrest bs);
        [exact FR2| exact STK2| lia| lia| exact ZS2| exact GB| lia| lia| lia| lia| lia| exact SA| exact MI2]. }
    intros ms' (w0 & w1 & w2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 & m' & -> & MU' & WM' & MI' & STK'
                & ZS' & GA' & GM' & GT').
    (* back at sp: env, frame, kept intervals *)
    pose proof (L_pop _ _ _ _ _ _ _ _ _ _ _ ENV2 ENV ltac:(rewrite E32; lia) STKF) as ENVp2.
    assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr ((p, 7176) :: O)) m2 m').
    { eapply munch_weaken; [| exact MU']. intros x Hx. cbn [fp_of map fst snd outside] in Hx |- *.
      destruct Hx as (H1 & H2 & H3). destruct (IBridge.ib_outside_owned addr O _ x OWS H3) as [HS _].
      repeat split; lia. }
    destruct (L_own _ _ _ _ _ _ _ _ ENVp2 MUo WM' MI') as [ENV' FRo].
    assert (DJf : disj_all [(addr p, addr p + 7176)] Kx)
      by exact (IBridge.ib_kx_fresh addr O sp Kx (addr p) 7176 lo KO DSJ HBp ltac:(lia)).
    assert (KP2' : keeps psegs Kx m2 m').
    { apply (GzCall.disj_all_keeps psegs _ Kx m2 m' MU' WM'). apply IBridge.ib_disj_cons; [exact DJs|].
      apply IBridge.ib_disj_cons; [exact DJ|].
      apply IBridge.ib_disj_cons; [exact DJf| apply IBridge.ib_disj_nil]. }
    unfold gz_post. exists w0, w1, w2, (wz 0), c1, c2, c3, c4, c5, c6, c7, w3, w4, w5, w6, F2, fc2, m'.
    split; [reflexivity|]. split; [exact FC2|].
    split.
    { eapply L_perm; [| exact ENV']. exact (Permutation_cons_append O (p, 7176)). }
    split; [eapply L_trans; [eapply L_trans; [exact FR01| exact Fm12]| exact FRo]|].
    split; [exact (GzCall.keeps_trans psegs Kx m m1 m' KP01 (GzCall.keeps_trans psegs Kx m1 m2 m' KP12' KP2'))|].
    cbv beta iota.
    apply IBridge.ib_rw_cells_app in ZS'. destruct ZS' as [ZP ZQ].
    replace (S + Z.of_nat (cells_size (gi_pub ni ai 0 no ao 0 p1 p2))) with (S + 48) in ZQ
      by (unfold gi_pub; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia).
    split; [apply bv_eq; vm_compute; reflexivity|].
    split; [exists p1, p2; exact ZP|].
    split.
    { unfold zri, zriG, gi_repG, gi_stateG. split.
      - exists (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (gi_zeros 4).
        split; [exact GA'| exact GT'].
      - exists (gi_dt14 (firstn 8 jrest)), (firstn 8 (skipn 8 (skipn 8 jrest))). unfold gi_privG. exact ZQ. }
    split; [exists (gi_zeros 6992); exact GM'|].
    split; [lia|]. split; [lia|]. exact DSJ.
  - (* NULL: Z_MEM_ERROR *)
    cbv beta iota in ENV2, R2. subst b0.
    cbv beta iota. apply implM_ret.
    pose proof (L_stk _ _ _ _ _ _ _ ENV2) as STK2. rewrite E32 in STK2.
    pose proof (L_mi _ _ _ _ _ _ _ ENV2) as MI2.
    eapply evt_mono; [eapply (gi2_null lo); [exact FR2| exact STK2| lia| lia| lia| exact MI2]|].
    intros ms' (w0 & w1 & w2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 & m' & -> & MU' & WM' & MI' & STK').
    pose proof (L_pop _ _ _ _ _ _ _ _ _ _ _ ENV2 ENV ltac:(rewrite E32; lia) STKF) as ENVp2.
    assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr O) m2 m').
    { eapply munch_weaken; [| exact MU']. intros x [H1 _]. split; [exact H1| exact I]. }
    destruct (L_own _ _ _ _ _ _ _ _ ENVp2 MUo WM' MI') as [ENV' FRo].
    assert (ZS3 : rw_cells psegs m' S (gi_pub ni ai ti no ao to p1 p2
                                       ++ [C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest])).
    { eapply rw_cells_transport; [exact ZS2| exact MU'| exact WM'|]. unfold gi_pub.
      cbn [app disjoint_from cells_size csize Nat.add]. split; [lia| exact I]. }
    unfold gz_post. exists w0, w1, w2, (wz (-4)), c1, c2, c3, c4, c5, c6, c7, w3, w4, w5, w6, F2, fc2, m'.
    split; [reflexivity|]. split; [exact FC2|]. split; [exact ENV'|].
    split; [eapply L_trans; [eapply L_trans; [exact FR01| exact Fm12]| exact FRo]|].
    split; [exact (GzCall.keeps_trans psegs Kx m m1 m' KP01 (GzCall.keeps_trans psegs Kx m1 m2 m' KP12'
                     (GzCall.disj_all_keeps psegs _ Kx m2 m' MU' WM' DJs)))|].
    cbv beta iota.
    apply IBridge.ib_rw_cells_app in ZS3. destruct ZS3 as [ZP ZQ].
    replace (S + Z.of_nat (cells_size (gi_pub ni ai ti no ao to p1 p2))) with (S + 48) in ZQ
      by (unfold gi_pub; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia).
    split; [apply bv_eq; vm_compute; reflexivity|]. split; [reflexivity|]. split; [exact ZP|].
    destruct (rw_cells_forget psegs m' _ _ ZQ) as (j & Hj). exists j. exact Hj.
Qed.

End Init2J.
