
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_DEndBr — deflateEnd's call contract through the instance on gzio_fuzzer's UBSan image (dend_spec's
    body; U-B2 row 12; t1-uncompress)

    The plain lineage's GzW/DEndBr at [usegs].  [UW_DEnd.dend_callU] at the stream relation [UW_DInstance.zrd]: the
    state's cells (strm back-pointer, status, the four block pointers) come from the kit's [DST], the stream's
    zalloc / zfree / opaque cells from its private part, the status from [dinv], and the model is
    [UW_DInstance.gd_end_of] with the gz layer's free.  The two alignments UBSan checks (the stream 8-aligned, the
    state block 16-aligned) come from U's [dlay_ok] ([lo_S], [lo_s]).  The stream's public part and the rest of
    its private part are carried as kept intervals of the call, so the post gives them back. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image Cells Step Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zlib_iface Z_dview Z_drep Z_dkit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_DInit2c UW_ZAlloc UW_DInstance UW_DEnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** A run of cells inside a run *)
Lemma rw_cells_mid : forall m A cs k j B, rw_cells usegs m A cs -> B = A + Z.of_nat (cells_size (firstn k cs)) ->
  rw_cells usegs m B (firstn j (skipn k cs)).
Proof.
  intros m A cs k j B H ->. rewrite <- (firstn_skipn k cs) in H. apply rw_cells_appU in H. destruct H as [_ H].
  rewrite <- (firstn_skipn j (skipn k cs)) in H. exact (GzCall.rw_cells_prefix usegs _ _ _ _ H).
Qed.

(** A run of cells is its bytes *)
Lemma rw_cells_cb : forall m A cs, rw_cells usegs m A cs -> rw_cells usegs m A [CB (cells_size cs) (cells_bytes cs)].
Proof.
  intros m A cs [[Hwf Hb] Hw]. split; [split|].
  - cbn. split; [apply cells_bytes_length; exact Hwf| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hb.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact Hw.
Qed.

Section DEndBr.
Context {St ptr IS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr (dstate ptr) IS.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable dinv : deflate_state -> Prop.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Hypothesis CPC_FREE : cpc_of CFree = (symaddr Symbols.Ubsan.s_free).
Hypothesis FREE : free_spec usegs gops cpc_of cstack_of addr env frame.
Hypothesis L_mi : law_mem_inv usegs env.
Hypothesis L_stk : law_stk usegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_perm : law_perm env.
Hypothesis L_own : law_own_write usegs addr env frame.
Hypothesis L_push : law_push usegs addr env.
Hypothesis L_pop : law_pop usegs env.
Hypothesis L_loc : law_frame_local usegs env frame.
Hypothesis L_refl : law_frame_refl frame.
Hypothesis L_trans : law_frame_trans frame.
Hypothesis L_mono : law_frame_mono frame.
Hypothesis L_above : law_frame_above frame.
Hypothesis L_heap : law_heap_below addr env.
(** PROPOSED env laws (as in [DBridge]) *)
Hypothesis L_pos : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => 0 < fst iv) (fp_of addr O).
Hypothesis L_sp : forall c s m O sp tp lo, env c s m O sp tp lo -> bv_unsigned sp < 2 ^ 62.
(** the state invariant's status (gz-deflate-arms' dinv: [Br_pat.PATG4_st]) *)
Hypothesis DINV_ST : forall x, dinv x -> ds_status x = 57 \/ ds_status x = 113 \/ ds_status x = 666.
(** deflateEnd's stack: its 32-byte frame, then free's *)
Hypothesis STK_END : 32 + cstack_of CFree <= cstack_of CDeflateEnd.
Hypothesis STK_FREE : 0 <= cstack_of CFree.

Lemma gz_post_monoK : forall {A : Type} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St)
    (m : mem) (lo : Z) (X K1 K2 : list (Z * Z)) (O' : A -> list (ptr * Z)) (R R' : A -> St -> mem -> word -> Prop)
    (r : A) (s' : St) (ms' : machine_state),
  (forall m', keeps usegs K1 m m' -> keeps usegs K2 m m') ->
  (forall r s' m' a0', keeps usegs K1 m m' -> R r s' m' a0' -> R' r s' m' a0') ->
  gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K1 O' R r s' ms' ->
  gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K2 O' R' r s' ms'.
Proof.
  intros A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K1 K2 O' R R' r s' ms' HK HR Hp.
  destruct Hp as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 &
                  E & H1 & H2 & H3 & H4 & H5).
  exists x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17.
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [apply HK; exact H4|].
  apply HR; [exact H4| exact H5].
Qed.

(** The intervals the gz layer owns lie off address 0 and below [lo]. *)
Lemma owned_bounds : forall c s m O sp tp lo W, env c s m O sp tp lo -> owned_in addr O W ->
  Forall (fun iv => 0 < fst iv /\ snd iv <= lo) W.
Proof.
  intros c s m O sp tp lo W E OW. pose proof (L_heap _ _ _ _ _ _ _ E) as HB. pose proof (L_pos _ _ _ _ _ _ _ E) as HI.
  rewrite Forall_forall in HB, HI. unfold owned_in in OW. refine (Forall_impl _ _ OW).
  intros iv (lo' & hi' & Hin & H1 & H2). specialize (HB _ Hin). specialize (HI _ Hin). cbn in HB, HI. lia.
Qed.

Lemma dend_bridgeU : forall (O : list (ptr * Z)) (S ni ai ti no ao to : Z) (d : dstate ptr) (p1 p2 : list byte)
    (Kx : list (Z * Z))
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z),
  disj_all (dstate_fp addr dblocks S d) Kx -> owned_in addr O [(S, S + ZSTREAM_SIZE)] ->
  Forall (fun iv => owned_in addr O [iv] \/ bv_unsigned sp <= fst iv) Kx ->
  env c s m (O ++ dblocks d) sp tp lo ->
  rw_cells usegs m S (zs_head ni ai ti no ao to p1 p2) -> zrd addr dinv m S d ->
  lo <= bv_unsigned sp - cstack_of CDeflateEnd -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  implM usegs (gd_end_of (gfree gops) d) s
    (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] Kx (fun _ => O)
       (fun rc _ m' a0' => a0' = gzw rc /\ rw_cells usegs m' S (zs_head ni ai ti no ao to p1 p2)
          /\ (exists j, rw_cells usegs m' (S + ZSTREAM_PUB) [CB 64 j])))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_DENDU) fc None m (seg_rom usegs)).
Proof.
  intros until lo. intros DJ OW KO ENV ZH ZRD LOSP SP16 FRM.
  unfold ZSTREAM_SIZE, ZSTREAM_PUB in *.
  destruct ZRD as ((p3 & resv & PR) & DS & INV).
  pose proof (DINV_ST _ INV) as HST.
  pose proof (st_A _ _ _ _ DS) as (h1 & h2 & h3 & h4 & h5 & GA0).
  (* UBSan's alignment checks: the stream and the state block, from the layout *)
  pose proof (st_lay _ _ _ _ DS) as LAYd. pose proof (lo_S _ LAYd) as (_ & S8 & _).
  pose proof (lo_s _ LAYd) as BKs. unfold blk_ok in BKs. cbn [dlay_of dl_S dl_As] in S8, BKs.
  pose proof (L_sp _ _ _ _ _ _ _ ENV) as SPB.
  (* where the stream and the blocks are *)
  assert (OW' : owned_in addr (O ++ dblocks d) [(S, S + 112)]).
  { apply (owned_in_incl addr O); [unfold fp_of; rewrite map_app; apply incl_appl, incl_refl| exact OW]. }
  pose proof (owned_bounds _ _ _ _ _ _ _ _ ENV OW') as BS. apply Forall_cons_iff in BS. destruct BS as [(BS1 & BS2) _].
  cbn [fst snd] in BS1, BS2.
  pose proof (L_heap _ _ _ _ _ _ _ ENV) as HB. pose proof (L_pos _ _ _ _ _ _ _ ENV) as HI.
  unfold fp_of in HB, HI. rewrite map_app in HB, HI. apply Forall_app in HB, HI. destruct HB as [_ HB]. destruct HI as [_ HI].
  unfold dblocks in HB, HI. cbn [map fst snd] in HB, HI.
  apply Forall_cons_iff in HB. destruct HB as [Hs HB]. apply Forall_cons_iff in HB. destruct HB as [Hw HB].
  apply Forall_cons_iff in HB. destruct HB as [Hp HB]. apply Forall_cons_iff in HB. destruct HB as [Hh HB].
  apply Forall_cons_iff in HB. destruct HB as [Hb _].
  apply Forall_cons_iff in HI. destruct HI as [Is HI]. apply Forall_cons_iff in HI. destruct HI as [Iw HI].
  apply Forall_cons_iff in HI. destruct HI as [Ip HI]. apply Forall_cons_iff in HI. destruct HI as [Ih HI].
  apply Forall_cons_iff in HI. destruct HI as [Ib _].
  cbn [fst snd] in Hs, Hw, Hp, Hh, Hb, Is, Iw, Ip, Ih, Ib.
  (* the cells deflateEnd reads *)
  assert (GA : rw_cells usegs m (addr (dd_s d))
                 [C8 (wz S); C4 (wz (ds_status (dd_x d))); CB 4 h1; C8 (wz (oadr addr (Some (dd_b d))))])
    by exact (rw_cells_mid _ _ _ 0 4 (addr (dd_s d)) GA0 ltac:(cbn; lia)).
  assert (GW : rw_cells usegs m (addr (dd_s d) + 96)
                 [C8 (wz (oadr addr (Some (dd_w d)))); C8 (wz (ds_window_size (dd_x d)));
                  C8 (wz (oadr addr (Some (dd_p d)))); C8 (wz (oadr addr (Some (dd_h d))))])
    by exact (rw_cells_mid _ _ _ 18 4 (addr (dd_s d) + 96) GA0 ltac:(cbn; lia)).
  assert (ZS : rw_cells usegs m (S + 56) [C8 (wz (addr (dd_s d))); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)])
    by exact (rw_cells_mid _ _ _ 1 4 (S + 56) PR ltac:(cbn; lia)).
  assert (MSG : rw_cells usegs m (S + 48) [C8 (wz (msg_ptr (cs_msg (ds_strm (dd_x d)))))])
    by exact (rw_cells_mid _ _ _ 0 1 (S + 48) PR ltac:(cbn; lia)).
  assert (TL : rw_cells usegs m (S + 88)
                 [C4 (wz (cs_data_type (ds_strm (dd_x d)))); CB 4 p3; C8 (wz (cs_adler (ds_strm (dd_x d)))); C8 resv])
    by exact (rw_cells_mid _ _ _ 5 4 (S + 88) PR ltac:(cbn; lia)).
  (* the allocations in deflateEnd's order *)
  assert (ENV' : env c s m (oblk (Some (dd_b d)) 65536 ++ oblk (Some (dd_h d)) 65536 ++ oblk (Some (dd_p d)) 65536
                            ++ oblk (Some (dd_w d)) 65536 ++ (dd_s d, 5968) :: O) sp tp lo).
  { eapply L_perm; [| exact ENV]. eapply perm_trans; [apply Permutation_app_comm|].
    change (Permutation (dblocks d ++ O) (rev (dblocks d) ++ O)). apply Permutation_app_tail. apply Permutation_rev. }
  (* the kept intervals, with the stream's public part and the rest of its private part *)
  assert (KD : disj_all [(S + 56, S + 64)] (Kx ++ [(S, S + 56); (S + 88, S + 112)])).
  { unfold disj_all. apply Forall_app. split.
    - unfold disj_all, dstate_fp in DJ. refine (Forall_impl _ _ DJ). intros [a b] H. cbn [fst snd disjoint_from] in H |- *.
      destruct H as [H _]. unfold ZSTREAM_PUB, ZSTREAM_SIZE in H. split; [lia| exact I].
    - repeat constructor; cbn; lia. }
  assert (KO' : Forall (fun iv => owned_in addr O [iv] \/ bv_unsigned sp <= fst iv)
                  (Kx ++ [(S, S + 56); (S + 88, S + 112)])).
  { apply Forall_app. split; [exact KO|].
    apply Forall_cons; [left; eapply owned_in_shrink; [exact OW| lia| lia]|].
    apply Forall_cons; [left; eapply owned_in_shrink; [exact OW| lia| lia]| apply Forall_nil]. }
  change (gd_end_of (gfree gops) d)
    with (dend_act gops (Some (dd_b d)) (Some (dd_h d)) (Some (dd_p d)) (Some (dd_w d)) (dd_s d) (dend_rc (ds_status (dd_x d)))).
  eapply implM_mono.
  { eapply (dend_callU gops cpc_of cstack_of addr env frame CPC_FREE FREE L_mi L_stk L_sep L_own L_push L_pop L_loc
              L_trans L_mono L_above L_refl O S (ds_status (dd_x d)) _ _ _ _ (dd_s d) (wz 0) (wz (ds_window_size (dd_x d)))
              h1 (Kx ++ [(S, S + 56); (S + 88, S + 112)]));
      [ lia | lia | lia | lia | lia | lia | lia | exact OW | exact KO' | exact KD
      | cbn [opos]; lia | cbn [opos]; lia | cbn [opos]; lia | cbn [opos]; lia
      | exact ENV' | exact ZS | exact GA | exact GW | lia | exact STK_FREE | exact SP16 | exact FRM ]. }
  intros r s' ms' P. eapply gz_post_monoK; [| | exact P].
  - intros m' KP. eapply GzCall.keeps_incl; [exact KP| apply incl_appl, incl_refl].
  - intros rc s'' m' a0' KP (EA & ZSF). split; [exact EA|].
    assert (AG1 : GzCall.agree_on m m' S 56)
      by (eapply GzCall.keeps_agree_iv; [exact KP| apply in_or_app; right; left; reflexivity| lia| lia]).
    assert (AG2 : GzCall.agree_on m m' (S + 88) 24)
      by (eapply GzCall.keeps_agree_iv; [exact KP| apply in_or_app; right; right; left; reflexivity| lia| lia]).
    split.
    + apply (GzCall.rw_cells_agree usegs m m' _ _ ZH). intros y Hy. apply AG1. cbn [zs_head cells_size csize] in Hy. lia.
    + pose proof (GzCall.rw_cells_agree usegs m m' _ _ MSG ltac:(intros y Hy; apply AG1; cbn in Hy; lia)) as MSG'.
      pose proof (GzCall.rw_cells_agree usegs m m' _ _ TL ltac:(intros y Hy; apply AG2; cbn in Hy; lia)) as TL'.
      assert (ZT : rw_cells usegs m' (S + 56)
                     ([C8 (wz 0); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)]
                      ++ [C4 (wz (cs_data_type (ds_strm (dd_x d)))); CB 4 p3; C8 (wz (cs_adler (ds_strm (dd_x d))));
                          C8 resv])).
      { apply GzCall.rw_cells_app_intro; [exact ZSF|]. replace (S + 56 + Z.of_nat (cells_size _)) with (S + 88)
          by (cbn; lia). exact TL'. }
      assert (ALL : rw_cells usegs m' (S + 48) ([C8 (wz (msg_ptr (cs_msg (ds_strm (dd_x d)))))] ++
                     ([C8 (wz 0); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)]
                      ++ [C4 (wz (cs_data_type (ds_strm (dd_x d)))); CB 4 p3; C8 (wz (cs_adler (ds_strm (dd_x d))));
                          C8 resv]))).
      { apply GzCall.rw_cells_app_intro; [exact MSG'|]. replace (S + 48 + Z.of_nat (cells_size _)) with (S + 56)
          by (cbn; lia). exact ZT. }
      eexists. exact (rw_cells_cb _ _ _ ALL).
Qed.

End DEndBr.
