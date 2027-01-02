(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)


From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_iface D_defs D_kit D_libiface D_clx L_libA Zlib_iface Zh_needs Zh_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Local Notation wz := (Z_to_bv 64).


Ltac pick_range :=
  first [ eexists _, _; split; [left; reflexivity| lia]
        | eexists _, _; split; [right; left; reflexivity| lia]
        | eexists _, _; split; [right; right; left; reflexivity| lia]
        | eexists _, _; split; [right; right; right; left; reflexivity| lia]
        | eexists _, _; split; [right; right; right; right; left; reflexivity| lia]
        | eexists _, _; split; [right; right; right; right; right; left; reflexivity| lia]
        | eexists _, _; split; [right; right; right; right; right; right; left; reflexivity| lia] ].


Ltac no_range H :=
  let lo := fresh "lo" in let hi := fresh "hi" in let HIn := fresh "HIn" in let Hr := fresh "Hr" in
  destruct H as (lo & hi & HIn & Hr); cbn [In] in HIn;
  repeat (let E := fresh "E" in destruct HIn as [E|HIn]; [injection E as <- <-; lia|]); destruct HIn.


Definition FZ_CB : Z := e_fuzz + 0x28.    
Definition FZ_RA1 : Z := e_fuzz + 0x58.   
Definition FZ_RA2 : Z := e_fuzz + 0x68.   
Definition FZ_RA3 : Z := e_fuzz + 0x80.   
Definition FZ_RA4 : Z := e_fuzz + 0x94.   
Definition FZ_RA5 : Z := e_fuzz + 0x9c.   
Definition FZ_RA6 : Z := e_fuzz + 0xa4.   


Lemma fz_ras_agree : ZH_ALLOC_RAS = [FZ_RA1; FZ_RA2; FZ_RA5; FZ_RA6]
  /\ In [ZA_IINIT_RA; FZ_RA4] SITE_TRACES /\ In [ZA_UPDW_RA; ZH_TI_INFL_RA; FZ_RA4] SITE_TRACES.
Proof.
  split; [reflexivity|]. unfold SITE_TRACES. split; apply in_or_app; right; cbn [In];
  first [left; reflexivity| right; left; reflexivity].
Qed.

Lemma size_test_gen : forall k n, 0 <= n < 2^30 -> - 2^30 < k < 0 ->
  ((n + k) mod 18446744073709551616 < 18446744073709551616 + k + 1 <-> n < 1 \/ - k - 1 < n).
Proof.
  intros k n Hn Hk. destruct (Z.le_gt_cases 0 (n + k)) as [G|G].
  - rewrite Z.mod_small by lia. lia.
  - replace ((n + k) mod 18446744073709551616) with (n + k + 18446744073709551616)
      by (apply (Z.mod_unique_pos _ _ (-1)); lia). lia.
Qed.

Definition fz_frame (m : mem) (sp : Z) (j0 : list byte) (c3 c2 c1 c0 ra : word) : Prop :=
  rw_cells bsegs m (sp + -48) [CB 8 j0; C8 c3; C8 c2; C8 c1; C8 c0; C8 ra].

Lemma fz_ret_walk : forall (sp : Z) (x1 gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (c3 c2 c1 c0 ra : word) F fc (m : mem) (j0 : list byte) (lo : Z),
  stk bsegs m lo (sp + -48) -> SEGTOP_A <= lo -> lo + 0x1000 <= sp -> sp mod 16 = 0 -> sp < 2^47 ->
  fz_frame m sp j0 c3 c2 c1 c0 ra -> mem_inv bsegs m ->
  evt bsegs (fun ms' => ms' = MS (mkR ra (wz sp) gp tp t0 t1 t2 c0 c1 (wz 0) a1 a2 a3 a4 a5 a6 a7 c2 c3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom bsegs)
                       /\ stk bsegs m lo sp)
    (MS (mkR x1 (wz (sp + -48)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz FZ_RA6) fc None m (seg_rom bsegs)).
Proof.
  intros until lo. intros ST LO0 LO SP16 SPT FR MI.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in LO0. unfold fz_frame in FR. unfold FZ_RA6, e_fuzz.
  assert (EU : bv_unsigned (Z_to_bv 64 (sp + -48)) = sp + -48) by (apply unsigned_lit; lia).
  do 7 step. release_frame FR ST sp. step.
  apply evt_done. split; [reflexivity| exact ST].
Qed.

Lemma fz_pro_walk : forall (sp : Z) (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (D n lo : Z),
  compressBound_stmtA ->
  stk bsegs m lo sp -> SEGTOP_A <= lo -> lo + 0x1000 <= sp -> sp mod 16 = 0 -> sp < 2^47 -> 0 <= n < 2^26 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists j0 m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
               ms' = MS (mkR (wz FZ_CB) (wz (sp + -48)) gp tp t0' t1' t2' (wz n) s1 a0' a1' a2' a3' a4' a5' a6' a7' (wz D) s3
                             s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (wz FZ_CB) fc None m' (seg_rom bsegs)
               /\ munch [(sp + -48, sp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
               /\ fz_frame m' sp j0 s3 s2 s1 s0 ra /\ stk bsegs m' lo (sp + -48)
               /\ (1 <= n <= ZH_MAX -> a0' = wz (z_bound za n)))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz D) (wz n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz e_fuzz) fc None m (seg_rom bsegs)).
Proof.
  intros until lo. intros CBD ST LO0 LO SP16 SPT HN MI.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in LO0.
  pose proof (munch_refl [(sp + -48, sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold fz_frame, e_fuzz.
  assert (EU : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; lia).
  carve_frame 48%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 48 junk [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  do 9 zstep. zstep.
  eapply evt_cut.
  { eapply evt_eq; [| eapply (CBD (wz FZ_CB))]; [reflexivity| idtac| reflexivity| exact MI]. lia. }
  intros ms' (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & -> & HB).
  rewrite (ret_pc_even FZ_CB) by (unfold FZ_CB, e_fuzz; first [lia| reflexivity]).
  apply evt_done. do 17 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact FR|]. split; [exact ST| exact HB].
Qed.

Lemma fz_size_walk : forall (sp : Z) (gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (c3 c2 c1 c0 ra : word) F fc (m : mem) (D n cl lo : Z) (j0 : list byte) (v1 v2 : word),
  stk bsegs m lo (sp + -48) -> SEGTOP_A <= lo -> lo + 0x1000 <= sp -> sp mod 16 = 0 -> sp < 2^47 -> 0 <= n < 2^26 ->
  fz_frame m sp j0 c3 c2 c1 c0 ra -> mem_inv bsegs m ->
  rw_cells bsegs m ZH_DATALEN [C8 v1] -> rw_cells bsegs m ZH_DATA [C8 v2] ->
  (1 <= n <= ZH_MAX -> a0 = wz cl) ->
  evt bsegs (fun ms' =>
      ((n < 1 \/ ZH_MAX < n) /\ exists b1 b2 b3 b4 b5 b6 b7,
         ms' = MS (mkR ra (wz sp) gp tp t0 t1 t2 c0 c1 (wz 0) b1 b2 b3 b4 b5 b6 b7 c2 c3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (ret_pc ra) fc None m (seg_rom bsegs) /\ stk bsegs m lo sp)
      \/ (1 <= n <= ZH_MAX /\ exists m' b2,
         ms' = MS (mkR (wz FZ_RA1) (wz (sp + -48)) gp tp t0 t1 t2 (wz n) (wz cl) (wz 1) (wz cl) b2 a3 a4 a5 a6 a7 (wz D) s3
                       s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz e_calloc) fc None m' (seg_rom bsegs)
         /\ munch [(ZH_DATALEN, ZH_DATALEN + 8); (ZH_DATA, ZH_DATA + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
         /\ fz_frame m' sp j0 c3 c2 c1 c0 ra /\ stk bsegs m' lo (sp + -48) /\ zh_statics m' D n))
    (MS (mkR (wz FZ_CB) (wz (sp + -48)) gp tp t0 t1 t2 (wz n) s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz D) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz FZ_CB) fc None m (seg_rom bsegs)).
Proof.
  intros until v2. intros ST LO0 LO SP16 SPT HN FR MI DL DA HA0.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in LO0.
  pose proof (munch_refl [(ZH_DATALEN, ZH_DATALEN + 8); (ZH_DATA, ZH_DATA + 8)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold zh_statics. unfold ZH_DATALEN, ZH_DATA in MU, DL, DA |- *.
  pose proof FR as FR0.
  unfold e_fuzz, FZ_CB, FZ_RA1, e_calloc, fz_frame in *.
  do 3 zstep. zstep.
  if_cases KSZ; zify_cond KSZ.
  - apply (size_test_gen (-1048577) n ltac:(lia) ltac:(lia)) in KSZ.
    eapply evt_cut.
    + eapply evt_eq; [| eapply (fz_ret_walk sp _ gp tp t0 t1 t2 _ _ _ _ _ _ _ _ _ _ _ _ s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 c3 c2 c1 c0 ra F fc m j0 lo
               ST LO0 LO SP16 SPT FR0 MI)]. reflexivity.
    + intros ms' (-> & ST'). apply evt_done. left. split; [unfold ZH_MAX; lia|].
      do 7 eexists. split; [reflexivity| exact ST'].
  - assert (SZ : 1 <= n <= 1048576).
    { pose proof (size_test_gen (-1048577) n ltac:(lia) ltac:(lia)) as [_ STT].
      destruct (Z.lt_ge_cases n 1) as [X|X]; [exfalso; pose proof (STT (or_introl X)); lia|].
      destruct (Z.lt_ge_cases 1048576 n) as [Y|Y]; [exfalso; pose proof (STT (or_intror Y)); lia| lia]. }
    pose proof (HA0 ltac:(unfold ZH_MAX; lia)) as ->.
    do 5 zstep. do 3 zstep.
    apply evt_done. right. split; [unfold ZH_MAX; lia|].
    do 2 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [exact FR|]. split; [exact ST| split; [exact DL| exact DA]].
Qed.


Lemma fz_w2 : forall (sp : Z) (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem) (n cl p1 : Z),
  evt bsegs (fun ms' => ms' = MS (mkR (wz FZ_RA2) (wz (sp + -48)) gp tp t0 t1 t2 (wz n) (wz cl) (wz 1) (wz n) a2 a3 a4 a5 a6 a7 (wz p1) s3
                                      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz e_calloc) fc None m (seg_rom bsegs))
    (MS (mkR (wz FZ_RA1) (wz (sp + -48)) gp tp t0 t1 t2 (wz n) (wz cl) (wz p1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz FZ_RA1) fc None m (seg_rom bsegs)).
Proof.
  intros. unfold FZ_RA1, FZ_RA2, e_fuzz, e_calloc.
  do 4 zstep. apply evt_done. reflexivity.
Qed.


Lemma fz_w3 : forall (sp : Z) (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem) (n cl p1 p2 : Z),
  0 < p1 < 2^64 -> 0 < p2 < 2^64 ->
  evt bsegs (fun ms' => ms' = MS (mkR (wz FZ_RA3) (wz (sp + -48)) gp tp t0 t1 t2 (wz n) (wz cl) (wz p1) (wz cl) a2 a3 a4 a5 a6 a7 (wz p1) (wz p2)
                                      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz e_test_deflate) fc None m (seg_rom bsegs))
    (MS (mkR (wz FZ_RA2) (wz (sp + -48)) gp tp t0 t1 t2 (wz n) (wz cl) (wz p2) a1 a2 a3 a4 a5 a6 a7 (wz p1) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz FZ_RA2) fc None m (seg_rom bsegs)).
Proof.
  intros until p2. intros P1 P2. unfold FZ_RA2, FZ_RA3, e_fuzz, e_test_deflate.
  zstep. zstep. if_cases K1; zify_cond K1; [exfalso; rewrite ?unsigned_lit in K1 by lia; rewrite ?Z.mod_small in K1 by lia; lia|].
  zstep. if_cases K2; zify_cond K2; [exfalso; rewrite ?unsigned_lit in K2 by lia; rewrite ?Z.mod_small in K2 by lia; lia|].
  do 3 zstep. apply evt_done. reflexivity.
Qed.

Lemma fz_w4 : forall (sp : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem) (n cl p1 p2 : Z),
  evt bsegs (fun ms' => ms' = MS (mkR (wz FZ_RA4) (wz (sp + -48)) gp tp t0 t1 t2 (wz n) (wz cl) (wz p1) (wz cl) (wz p2) (wz n) a4 a5 a6 a7 (wz p1) (wz p2)
                                      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz e_test_inflate) fc None m (seg_rom bsegs))
    (MS (mkR (wz FZ_RA3) (wz (sp + -48)) gp tp t0 t1 t2 (wz n) (wz cl) a0 a1 a2 a3 a4 a5 a6 a7 (wz p1) (wz p2) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz FZ_RA3) fc None m (seg_rom bsegs)).
Proof.
  intros. unfold FZ_RA3, FZ_RA4, e_fuzz, e_test_inflate.
  do 5 zstep. apply evt_done. reflexivity.
Qed.

Lemma fz_w5 : forall (sp : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem) (n cl p1 p2 : Z),
  evt bsegs (fun ms' => ms' = MS (mkR (wz FZ_RA5) (wz (sp + -48)) gp tp t0 t1 t2 (wz n) (wz cl) (wz p1) a1 a2 a3 a4 a5 a6 a7 (wz p1) (wz p2)
                                      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz e_free) fc None m (seg_rom bsegs))
    (MS (mkR (wz FZ_RA4) (wz (sp + -48)) gp tp t0 t1 t2 (wz n) (wz cl) a0 a1 a2 a3 a4 a5 a6 a7 (wz p1) (wz p2) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz FZ_RA4) fc None m (seg_rom bsegs)).
Proof.
  intros. unfold FZ_RA4, FZ_RA5, e_fuzz, e_free.
  do 2 zstep. apply evt_done. reflexivity.
Qed.

Lemma fz_w6 : forall (sp : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem) (n cl p1 p2 : Z),
  evt bsegs (fun ms' => ms' = MS (mkR (wz FZ_RA6) (wz (sp + -48)) gp tp t0 t1 t2 (wz n) (wz cl) (wz p2) a1 a2 a3 a4 a5 a6 a7 (wz p1) (wz p2)
                                      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz e_free) fc None m (seg_rom bsegs))
    (MS (mkR (wz FZ_RA5) (wz (sp + -48)) gp tp t0 t1 t2 (wz n) (wz cl) a0 a1 a2 a3 a4 a5 a6 a7 (wz p1) (wz p2) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz FZ_RA5) fc None m (seg_rom bsegs)).
Proof.
  intros. unfold FZ_RA5, FZ_RA6, e_fuzz, e_free.
  do 2 zstep. apply evt_done. reflexivity.
Qed.

Lemma to_bytes_unsigned : forall bs : list byte, to_bytes (map bv_unsigned bs) = bs.
Proof.
  intros bs. unfold to_bytes. rewrite map_map.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [map]. rewrite IH. f_equal. apply stdpp.bitvector.definitions.Z_to_bv_bv_unsigned.
Qed.

Lemma to_bytes_zeros : forall k, to_bytes (zrepeat 0 k) = repeat z8 (Z.to_nat k).
Proof. intros k. unfold to_bytes, zrepeat, z8. apply map_repeat. Qed.

Lemma unsigned_bytes : forall bs : list byte, Forall (fun c => 0 <= c < 256) (map bv_unsigned bs).
Proof.
  intros bs. apply Forall_map. apply Forall_forall. intros b _.
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

Lemma zlength_unsigned : forall bs : list byte, zlength (map bv_unsigned bs) = Z.of_nat (length bs).
Proof. intros bs. unfold zlength. rewrite length_map. reflexivity. Qed.

Lemma dloop1_len : forall fuel d cl dsa out r, dloop1 za fuel d cl dsa out = Some r -> zlength (snd r) = zlength out.
Proof.
  induction fuel as [|f IH]; intros d cl dsa out r H; cbn [dloop1] in H; [discriminate|]. cbv zeta in H.
  match type of H with context [if ?b then _ else _] => destruct b end.
  - destruct (d_call za d dsa Z_NO_FLUSH) as [[dsa' bs] rc].
    match type of H with context [if ?b then _ else _] => destruct b; [| discriminate] end.
    match type of H with context [if ?b then _ else _] => destruct b; [| discriminate] end.
    rewrite (IH _ _ _ _ _ H). apply zstore_length.
  - injection H as <-. reflexivity.
Qed.

Lemma dloop2_len : forall fuel d cl dsa out r, dloop2 za fuel d cl dsa out = Some r -> zlength (snd r) = zlength out.
Proof.
  induction fuel as [|f IH]; intros d cl dsa out r H; cbn [dloop2] in H; [discriminate|]. cbv zeta in H.
  destruct (d_call za d dsa Z_FINISH) as [[dsa' bs] rc].
  match type of H with context [if ?b then _ else _] => destruct b; [| discriminate] end.
  match type of H with context [if ?b then _ else _] => destruct b end.
  - injection H as <-. cbn [snd]. apply zstore_length.
  - match type of H with context [if ?b then _ else _] => destruct b; [| discriminate] end.
    rewrite (IH _ _ _ _ _ H). apply zstore_length.
Qed.

Lemma test_deflate_pure_len : forall d cl out, 0 <= cl -> test_deflate_pure za d cl = Some out -> zlength out = cl.
Proof.
  intros d cl out Hcl H. unfold test_deflate_pure in H.
  destruct (dloop1 za (ZD_FUEL d cl) d cl (d_init za, 0) (zrepeat 0 cl)) as [[dsa1 out1]|] eqn:E1; [| discriminate].
  destruct (dloop2 za (ZD_FUEL d cl) d cl dsa1 out1) as [[dsa2 out2]|] eqn:E2; [| discriminate].
  destruct (d_end za (fst dsa2) =? Z_OK); [| discriminate]. injection H as <-.
  pose proof (dloop2_len _ _ _ _ _ _ E2) as L2. pose proof (dloop1_len _ _ _ _ _ _ E1) as L1. cbn [snd] in L1, L2.
  rewrite L2, L1. unfold zlength, zrepeat. rewrite repeat_length. apply Z2Nat.id. exact Hcl.
Qed.

Lemma live_remove_id : forall p l, (forall q k, In (q, k) l -> q <> p) -> live_remove p l = l.
Proof.
  intros p l H. unfold live_remove. induction l as [|[q k] l IH]; [reflexivity|].
  rewrite stdpp.list_basics.list.filter_cons_True.
  - f_equal. apply IH. intros q' k' Hin. apply (H q' k'). right. exact Hin.
  - cbn [fst]. replace (q =? p) with false by (symmetry; apply Z.eqb_neq; apply (H q k); left; reflexivity). exact I.
Qed.

Lemma live_remove_mid : forall p n l1 l2, (forall q k, In (q, k) (l1 ++ l2) -> q <> p) -> live_remove p (l1 ++ (p, n) :: l2) = l1 ++ l2.
Proof.
  intros p n l1 l2 H. unfold live_remove. induction l1 as [|[q k] l1 IH].
  - cbn [app]. rewrite stdpp.list_basics.list.filter_cons_False.
    + exact (live_remove_id p l2 H).
    + cbn [fst]. rewrite Z.eqb_refl. cbn. intros X. exact X.
  - cbn [app]. rewrite stdpp.list_basics.list.filter_cons_True.
    + f_equal. apply IH. intros q' k' Hin. apply (H q' k'). right. exact Hin.
    + cbn [fst]. replace (q =? p) with false by (symmetry; apply Z.eqb_neq; apply (H q k); left; reflexivity). exact I.
Qed.

Lemma outside_app_l : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x.
Proof. induction W1 as [|[lo hi] W1 IH]; intros W2 x H; [exact I|]. cbn in H |- *. destruct H as [H1 H2]. split; [exact H1| eapply IH; exact H2]. Qed.

Lemma outside_app_r : forall W1 W2 x, outside (W1 ++ W2) x -> outside W2 x.
Proof. induction W1 as [|[lo hi] W1 IH]; intros W2 x H; [exact H|]. cbn in H. destruct H as [_ H2]. eapply IH; exact H2. Qed.

Lemma outside_of_not_in : forall W x, ~ in_ranges W x -> outside W x.
Proof.
  induction W as [|[lo hi] W IH]; intros x H; [exact I|]. cbn [outside]. split.
  - intros Hx. apply H. exists lo, hi. split; [left; reflexivity| exact Hx].
  - apply IH. intros (lo' & hi' & HIn & Hr). apply H. exists lo', hi'. split; [right; exact HIn| exact Hr].
Qed.

Lemma not_in_of_outside : forall W x, outside W x -> ~ in_ranges W x.
Proof.
  induction W as [|[lo hi] W IH]; intros x H (lo' & hi' & HIn & Hr); [destruct HIn|]. cbn [outside] in H. destruct H as [H1 H2].
  destruct HIn as [E|HIn]; [injection E as <- <-; lia|]. apply (IH x H2). exists lo', hi'. split; [exact HIn| exact Hr].
Qed.

Lemma in_live_cons : forall p n l x, in_live l x -> in_live ((p, n) :: l) x.
Proof. intros p n l x (q & k & HIn & Hr). exists q, k. split; [right; exact HIn| exact Hr]. Qed.

Lemma in_live_app : forall l1 l x, in_live l x -> in_live (l1 ++ l) x.
Proof. intros l1 l x (q & k & HIn & Hr). exists q, k. split; [apply in_or_app; right; exact HIn| exact Hr]. Qed.


Lemma harness_oor : forall bs : list byte, (Z.of_nat (length bs) < 1 \/ ZH_MAX < Z.of_nat (length bs)) -> harness_msg (map bv_unsigned bs) = [].
Proof.
  intros bs H. unfold harness_msg, harness_stderr. rewrite zlength_unsigned.
  replace ((Z.of_nat (length bs) <? 1) || (ZH_MAX <? Z.of_nat (length bs))) with true
    by (symmetry; apply orb_true_iff; destruct H; [left| right]; apply Z.ltb_lt; lia).
  reflexivity.
Qed.

Lemma harness_inrange : forall (bs : list byte) out, 1 <=Z.of_nat (length bs) <= ZH_MAX ->
  test_deflate_pure za (map bv_unsigned bs) (z_bound za (Z.of_nat (length bs))) = Some out ->
  harness_msg (map bv_unsigned bs) =
    test_inflate_stderr za (map bv_unsigned bs) out (Z.of_nat (length bs)) (z_bound za (Z.of_nat (length bs))).
Proof.
  intros bs out H E. unfold harness_msg, harness_stderr. rewrite zlength_unsigned.
  replace ((Z.of_nat (length bs) <? 1) || (ZH_MAX <? Z.of_nat (length bs))) with false
    by (symmetry; apply orb_false_iff; split; apply Z.ltb_ge; lia).
  rewrite (norm8_id _ (unsigned_bytes bs)). rewrite E. reflexivity.
Qed.

Lemma costs_room : forall cl n, 0 < cl <= ZB_MAX -> 0 < n <= ZH_MAX ->
  0 <= mcost cl /\ 0 <= mcost n /\ 0 <= ZH_TD_COST /\ 0 <= ZH_TI_COST
  /\ mcost cl + mcost n + ZH_TD_COST + ZH_TI_COST + 16 <= FUZZ_COST.
Proof.
  intros cl n Hc Hn.
  assert (ETD : ZH_TD_COST = ltac:(let v := eval vm_compute in ZH_TD_COST in exact v)) by (vm_compute; reflexivity).
  assert (ETI : ZH_TI_COST = ltac:(let v := eval vm_compute in ZH_TI_COST in exact v)) by (vm_compute; reflexivity).
  assert (EZB : ZB_MAX = ltac:(let v := eval vm_compute in ZB_MAX in exact v)) by (vm_compute; reflexivity).
  rewrite ETD, ETI. rewrite EZB in Hc. unfold ZH_MAX in Hn. unfold mcost, FUZZ_COST.
  destruct (cl <=? 64512); destruct (n <=? 64512); lia.
Qed.


Lemma cs_range : forall x, client_static x -> 0x10000 <= x < SEGTOP_A.
Proof. intros x (H & _). unfold CLIENT_STATIC in H. unfold SEGTOP_A. destruct H as (lo & hi & HIn & Hr). cbn [In] in HIn.
  repeat (let E := fresh "E" in destruct HIn as [E|HIn]; [injection E as <- <-; lia|]); destruct HIn.
Qed.

Lemma libfp_static : forall x, in_ranges LIB_FP x -> client_static x.
Proof.
  intros x (lo & hi & HIn & Hr). unfold LIB_FP in HIn. cbn [In] in HIn.
  split.
  - unfold in_ranges, CLIENT_STATIC. cbn [In].
    repeat (let E := fresh "E" in destruct HIn as [E|HIn]; [injection E as <- <-; pick_range|]); destruct HIn.
  - intros HR. unfold RT_STATIC in HR.
    repeat (let E := fresh "E" in destruct HIn as [E|HIn]; [injection E as <- <-; no_range HR|]); destruct HIn.
Qed.

Lemma data_libfp : forall x, (ZH_DATALEN <= x < ZH_DATALEN + 8 \/ ZH_DATA <= x < ZH_DATA + 8) -> in_ranges LIB_FP x.
Proof. intros x H. unfold ZH_DATALEN, ZH_DATA in H. unfold in_ranges, LIB_FP. cbn [In]. destruct H as [H|H]; pick_range. Qed.

Lemma guard_static : forall x, SSP_GUARD <= x < SSP_GUARD + 8 -> client_static x.
Proof.
  intros x Hx. unfold SSP_GUARD in Hx. split.
  - unfold in_ranges, CLIENT_STATIC. cbn [In]. pick_range.
  - intros HR. unfold RT_STATIC in HR. no_range HR.
Qed.

Lemma guard_not_libfp : forall x, SSP_GUARD <= x < SSP_GUARD + 8 -> ~ in_ranges LIB_FP x.
Proof. intros x Hx HL. unfold SSP_GUARD in Hx. unfold LIB_FP in HL. no_range HL. Qed.

Section FuzzCPS.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Hypothesis AF : art_facts RT.
Hypothesis CBD : compressBound_stmtA.
Hypothesis TDEF : test_deflate_cpsA RT.
Hypothesis TINF : test_inflate_cpsA RT OUT_rep ERR_rep IO_FP.
Hypothesis NEEDS : zh_needs RT OUT_rep ERR_rep IO_FP.

Hypothesis LIB_stat : forall m, LIB m -> exists v1 v2, rw_cells bsegs m ZH_DATALEN [C8 v1] /\ rw_cells bsegs m ZH_DATA [C8 v2].
Hypothesis LIB_set : forall m m' D n, LIB m -> munch [(ZH_DATALEN, ZH_DATALEN + 8); (ZH_DATA, ZH_DATA + 8)] m m' -> zh_statics m' D n -> LIB m'.
Hypothesis LIB_loc : fp_local LIB_FP LIB.

Hypothesis LIB_libA : forall m, LIB m -> L_libA.LIB_A m.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ outside LIB_FP x.

Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, FUZZ_STACK, ZH_TEST_STACK, ZA_STACK in *; lia.

Local Ltac szlia H := unfold ZH_DATALEN, ZH_DATA, SSP_GUARD in *; cbn in H; lia.


Lemma unpackA : forall Σ PMc (Pm : machine_state -> Prop) c, ASTA RT Σ PMc Pm c -> exists ms, Pm ms /\ ASTA RT Σ PMc (eq ms) c.
Proof using AF. intros Σ PMc Pm c H. eapply ASTA_unpack; try eassumption. Qed.
Lemma conseqA : forall Σ PMc (Pm Pm' : machine_state -> Prop) c, ASTA RT Σ PMc Pm c -> (forall ms, Pm ms -> Pm' ms) -> ASTA RT Σ PMc Pm' c.
Proof using AF. intros Σ PMc Pm Pm' c H HP. eapply ASTA_conseq; try eassumption. Qed.
Lemma evtA : forall Σ F0 fs0 (Pm Q : machine_state -> Prop), (forall ms, Pm ms -> evt bsegs Q ms) ->
  cps bsegs (ASTA RT Σ (PMfd F0 fs0) Pm) (ASTA RT Σ (PMfd F0 fs0) Q).
Proof using AF. intros Σ F0 fs0 Pm Q H. eapply asta_evt; try eassumption. Qed.
Lemma pm_ms : forall F0 fs0, mat_stable (PMfd F0 fs0).
Proof using AF. intros F0 fs0. eapply PMfd_mat_stable; try eassumption. Qed.
Lemma pm_fd : forall F0 fs0, fdfs_only (PMfd F0 fs0).
Proof using AF. intros F0 fs0. eapply PMfd_fdfs_only; try eassumption. Qed.


Lemma live_apart : forall Σ m p k x, ART RT Σ m -> In (p, k) (rt_live RT Σ) ->
  (client_static x \/ rt_sp0 RT Σ - STACK_WIN <= x) -> ~ (p <= x < p + k).
Proof using AF.
  intros Σ m p k x HA HIn HS Hx. pose proof (af_live_range RT AF Σ m p k HA HIn) as (_ & R1 & R2).
  destruct HS as [HS|HS]; [pose proof (cs_range x HS); lia| lia].
Qed.


Lemma live_base_ne : forall Σ m p k q j l1 l2, ART RT Σ m -> rt_live RT Σ = l1 ++ (p, k) :: l2 -> In (q, j) (l1 ++ l2) ->
  0 < k -> 0 < j -> q <> p.
Proof using AF. intros Σ m p k q j l1 l2 HA E HIn Hk Hj Eq. subst q. pose proof (af_live_disj RT AF Σ m p k p j l1 l2 HA E HIn). lia. Qed.


Definition FK (L0 : list (Z * Z)) (usp x : Z) : Prop :=
  usp + -48 <= x < USTACK_TOP \/ (client_static x /\ ~ in_ranges IO_FP x) \/ in_live L0 x.


Definition FKS (L0 : list (Z * Z)) (usp x : Z) : Prop :=
  usp + -48 <= x < USTACK_TOP \/ client_static x \/ in_live L0 x.

Lemma FK_FKS : forall L0 usp x, FK L0 usp x -> FKS L0 usp x.
Proof. intros L0 usp x [H|[H|H]]; [left; exact H| right; left; exact (proj1 H)| right; right; exact H]. Qed.

Lemma FKS_client : forall L0 L Fr usp x, (forall p k, In (p, k) L0 -> In (p, k) L) -> FKS L0 usp x -> aclient L Fr (usp + -48) x.
Proof.
  intros L0 L Fr usp x HL [H|[H|(p & k & HIn & Hr)]].
  - left. exact H.
  - right; left. exact H.
  - right; right; left. exists p, k. split; [apply HL; exact HIn| exact Hr].
Qed.

Lemma FKS_not_blk : forall Σ' m' L0 usp p k x, ART RT Σ' m' -> In (p, k) (rt_live RT Σ') ->
  rt_sp0 RT Σ' - STACK_WIN <= usp + -48 ->
  (forall q j, In (q, j) L0 -> exists l1 l2, rt_live RT Σ' = l1 ++ (p, k) :: l2 /\ In (q, j) (l1 ++ l2)) ->
  FKS L0 usp x -> ~ (p <= x < p + k).
Proof using AF.
  intros Σ' m' L0 usp p k x HA HIn HSP HL [H|[H|(q & j & HIn0 & Hr)]].
  - apply (live_apart Σ' m' p k x HA HIn). right. lia.
  - apply (live_apart Σ' m' p k x HA HIn). left. exact H.
  - destruct (HL q j HIn0) as (l1 & l2 & E & HIn2). pose proof (af_live_disj RT AF Σ' m' p k q j l1 l2 HA E HIn2). lia.
Qed.

Lemma FK_not_io : forall Σ' m' L0 usp x, ART RT Σ' m' -> (forall q j, In (q, j) L0 -> In (q, j) (rt_live RT Σ')) ->
  SEGTOP_A <= usp + -48 -> FK L0 usp x -> outside IO_FP x.
Proof using AF IO_img.
  intros Σ' m' L0 usp x HA HL HSG FKx. apply outside_of_not_in. intros HIo.
  pose proof (proj1 (IO_img x HIo)) as HS.
  destruct FKx as [H|[H|(q & j & HIn0 & Hr)]].
  - pose proof (cs_range x HS). lia.
  - exact (proj2 H HIo).
  - apply (live_apart Σ' m' q j x HA (HL q j HIn0)); [left; exact HS| exact Hr].
Qed.

Lemma pres_static : forall L Fr sp m m' (P : Z -> Prop), rt_pres L Fr sp m m' -> (forall x, P x -> client_static x) -> agree_on P m m'.
Proof. intros L Fr sp m m' P PR H. eapply agree_of_pres; [exact PR|]. intros x Hx. right; left. exact (H x Hx). Qed.

Lemma io_static : forall x, in_ranges IO_FP x -> client_static x.
Proof using IO_img. intros x Hx. exact (proj1 (IO_img x Hx)). Qed.

Lemma libfp_not_io : forall x, in_ranges LIB_FP x -> ~ in_ranges IO_FP x.
Proof using IO_img. intros x HL HIo. exact (not_in_of_outside _ _ (proj2 (IO_img x HIo)) HL). Qed.


Theorem fuzz_one_of_inner : fuzz_one_cps RT OUT_rep ERR_rep IO_FP LIB.
Proof using AF AF_DRV CBD TDEF TINF NEEDS LIB_stat LIB_set LIB_loc LIB_libA OUT_loc ERR_loc IO_img.
  unfold fuzz_one_cps.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m d bs lo
    FD Ha0 Ha1 Htp Hd Hbs BYT PAY FRS LIVEP LMAX CRED S0OK LIBm ERR0 IOS ART0 MI0 ST0 LO1 LO2 SPT SP16 SPS.
  unfold cpsE. intros T c Hc Hk.
  subst a0 a1 tp.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  set (usp := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as USR. unfold bv_modulus in USR. change (bv_unsigned sp) with usp in USR.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  rewrite ESP in Hc, Hk.
  assert (EU : bv_unsigned (Z_to_bv 64 usp) = usp) by (apply unsigned_lit; lia).
  assert (EU48 : bv_unsigned (Z_to_bv 64 (usp + -48)) = usp + -48) by (apply unsigned_lit; ul).
  try rewrite EU in Hk.
  set (n := Z.of_nat (length bs)) in *.
  set (L0 := rt_live RT Σ) in *.
  set (dz := map bv_unsigned bs) in *.
  assert (ZLD : zlength dz = n) by (unfold dz, n; apply zlength_unsigned).
  assert (HN : 0 <= n < 2^26) by lia.
  assert (LOS : SEGTOP_A <= lo) by ul.
  assert (SG48 : SEGTOP_A <= usp + -48) by ul.
  assert (HSP48 : rt_sp0 RT Σ - STACK_WIN <= usp + -48) by ul.
  assert (SPM : (usp + -48) mod 16 = 0) by (clear - SP16; Z.div_mod_to_equations; lia).
  
  assert (NOTFR : forall x, aclient L0 (rt_frames RT Σ) usp x -> ~ (usp + -48 <= x < usp)).
  { intros x [H|[H|[(p & k & HIn & Hr)|[(f & k & HIn & _)|(f & k & HIn & _)]]]].
    - lia.
    - pose proof (cs_range x H). ul.
    - pose proof (af_live_range RT AF Σ m p k ART0 HIn). ul.
    - rewrite FRS in HIn. destruct HIn.
    - rewrite FRS in HIn. destruct HIn. }
  
  pose proof (fz_pro_walk usp ra gp (Z_to_bv 64 TP_A) t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m d n lo CBD ST0 LOS ltac:(ul) SP16 ltac:(ul) HN MI0) as W1.
  lazymatch type of W1 with evt bsegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
  clear W1. unfold entry_st in Hc.
  apply (cps_realizes bsegs _ _ _ c (evtA Σ F0 fs0 _ _ W1') Hc). intros c1 Hc1.
  destruct (unpackA Σ _ _ c1 Hc1) as (ms1 & POST1 & Hc1'). clear Hc1.
  destruct POST1 as (j0 & m1 & u0 & u1 & u2 & cb0 & cb1 & cb2 & cb3 & cb4 & cb5 & cb6 & cb7 & u3 & u4 & u5 & u6 & -> & MU1 & WM1 & MI1 & FR1 & ST1 & CBV).
  assert (KEEP1 : forall (P : Z -> Prop), (forall x, P x -> ~ (usp + -48 <= x < usp)) -> agree_on P m m1).
  { intros P HP. eapply agree_of_munch; [exact MU1|]. intros x Hx. cbn [outside]. split; [exact (HP x Hx)| exact I]. }
  assert (STAT1 : forall x, client_static x -> ~ (usp + -48 <= x < usp)) by (intros x Hx; pose proof (cs_range x Hx); ul).
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (usp + -48) ART0 HSP48); [| exact WM1].
    intros a Ha. apply MU1. cbn [outside]. split; [intros Hx; apply Ha; left; ul| exact I]. }
  assert (LIB1 : LIB m1) by exact (LIB_loc m m1 LIBm (KEEP1 (in_ranges LIB_FP) (fun x Hx => STAT1 x (libfp_static x Hx)))).
  destruct (LIB_stat m1 LIB1) as (v1 & v2 & DL1 & DA1).
  
  pose proof (fz_size_walk usp gp (Z_to_bv 64 TP_A) u0 u1 u2 s1 cb0 cb1 cb2 cb3 cb4 cb5 cb6 cb7 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
                s3 s2 s1 s0 ra F fc m1 d n (z_bound za n) lo j0 v1 v2 ST1 LOS ltac:(ul) SP16 ltac:(ul) HN FR1 MI1 DL1 DA1 CBV) as W2.
  lazymatch type of W2 with evt bsegs _ ?X =>
    assert (W2' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W2) end. clear W2.
  apply (cps_realizes bsegs _ _ _ c1 (evtA Σ F0 fs0 _ _ W2') Hc1'). clear Hc1'. intros c2 Hc2.
  destruct (unpackA Σ _ _ c2 Hc2) as (ms2 & POST2 & Hc2'). clear Hc2.
  destruct POST2 as [(BAD & b1 & b2 & b3 & b4 & b5 & b6 & b7 & -> & STB) | (GOOD & m2 & b2 & -> & MU2 & WM2 & MI2 & FR2 & ST2 & ZS2)].
  - 
    assert (HM : harness_msg dz = []) by (unfold dz; apply harness_oor; exact BAD).
    rewrite HM.
    change (evw 2 []) with (@nil event).
    assert (R : rz bsegs c2 T).
    { apply Hk. exists Σ, []. split.
      - eapply conseqA; [exact Hc2'|]. intros ms <-. exists m1.
        split; [do 16 eexists; reflexivity|].
        split; [split; [exact ART1| split; [exact MI1| exact STB]]|].
        split; [intros a HA HO; apply MU1; cbn [outside]; split; [exact (NOTFR _ HA)| exact I]|].
        split; [exact LIB1|].
        split; [exact (ERR_loc m m1 ERR0 (KEEP1 (in_ranges IO_FP) (fun x Hx => STAT1 x (io_static x Hx))))|].
        intros so HO. exact (OUT_loc so m m1 HO (KEEP1 (in_ranges IO_FP) (fun x Hx => STAT1 x (io_static x Hx)))).
      - split; [reflexivity|]. split; [unfold leak_ok, FUZZ_LEAK; cbn [length]; split; [lia| intros p k []]|].
        split; [exact FRS|]. split; [reflexivity|]. unfold FUZZ_COST in *. lia. }
    eapply rz_conseq'; [exact R|]. apply t_eq_sym. apply t_emit_nil_eq. eapply rz_nonempty. exact R.
  - 
    set (cl := z_bound za n) in *.
    pose proof (zo_bound the_zapi the_zapi_ok n ltac:(unfold ZH_MAX in *; lia)) as CLR. fold cl in CLR.
    pose proof (costs_room cl n CLR ltac:(unfold ZH_MAX in *; lia)) as (MC0 & MN0 & TD0 & TI0 & COST).
    assert (ZBX : ZB_MAX = 2097152) by (vm_compute; reflexivity).
    assert (CLB : 0 < cl <= 2097152) by lia.
    assert (NSP : n < usp + -48) by (unfold ZH_MAX in GOOD; ul).
    assert (ART2 : ART RT Σ m2).
    { apply (af_frame RT AF Σ m1 m2 (usp + -48) ART1 HSP48); [| exact WM2].
      intros a Ha. apply MU2. cbn [outside].
      split; [intros Hx; apply Ha; right; left; apply libfp_static; apply data_libfp; left; exact Hx|].
      split; [intros Hx; apply Ha; right; left; apply libfp_static; apply data_libfp; right; exact Hx| exact I]. }
    assert (LIB2 : LIB m2) by exact (LIB_set m1 m2 d n LIB1 MU2 ZS2).
    assert (KEEP2 : forall (P : Z -> Prop), (forall x, P x -> ~ in_ranges LIB_FP x) -> agree_on P m1 m2).
    { intros P HP. eapply agree_of_munch; [exact MU2|]. intros x Hx. cbn [outside].
      split; [intros Hy; apply (HP x Hx); apply data_libfp; left; exact Hy|].
      split; [intros Hy; apply (HP x Hx); apply data_libfp; right; exact Hy| exact I]. }
    pose proof (zn_calloc _ _ _ _ NEEDS) as CAL.
    pose proof (zn_free _ _ _ _ NEEDS) as FRE.
    assert (TPA : Z_to_bv 64 TP_A = Z_to_bv 64 TP_A) by reflexivity.
    assert (CO : forall Σ' (mm : mem), stk bsegs mm lo (usp + -48) -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
                   call_ok RT Σ' mm (Z_to_bv 64 (usp + -48)) lo).
    { intros Σ' mm STm SP'. unfold call_ok. rewrite EU48, SP'. split; [exact STm|]. split; [ul|]. split; [ul|]. split; [ul| exact SPM]. }
    assert (UW : forall r, In r ZH_ALLOC_RAS -> zh_unwind_ok (Z_to_bv 64 r) (Z_to_bv 64 n) (Z_to_bv 64 (usp + -48))).
    { intros r Hr. unfold zh_unwind_ok. rewrite EU48.
      rewrite (unsigned_lit r) by (unfold ZH_ALLOC_RAS in Hr; cbn [In] in Hr; lia).
      rewrite (unsigned_lit n) by lia. split; [exact Hr| left; lia]. }
    destruct fz_ras_agree as (ERAS & SITE1 & SITE2).
    assert (RA1 : In FZ_RA1 ZH_ALLOC_RAS) by (rewrite ERAS; left; reflexivity).
    assert (RA2 : In FZ_RA2 ZH_ALLOC_RAS) by (rewrite ERAS; right; left; reflexivity).
    assert (RA5 : In FZ_RA5 ZH_ALLOC_RAS) by (rewrite ERAS; right; right; left; reflexivity).
    assert (RA6 : In FZ_RA6 ZH_ALLOC_RAS) by (rewrite ERAS; right; right; right; left; reflexivity).
    
    assert (BSNE : bs <> []) by (intros E; unfold n in GOOD; rewrite E in GOOD; cbn in GOOD; lia).
    destruct PAY as [(pp & pk & PIN & PLO & PHI)|PAY]; [| exfalso; exact (BSNE PAY)].
    
    pose proof (CAL Σ (PMfd F0 fs0) (Z_to_bv 64 FZ_RA1) (Z_to_bv 64 (usp + -48)) gp (Z_to_bv 64 TP_A) u0 u1 u2
                  (Z_to_bv 64 n) (Z_to_bv 64 cl) (Z_to_bv 64 1) (Z_to_bv 64 cl) b2 cb3 cb4 cb5 cb6 cb7 (Z_to_bv 64 d) s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
                  F fc m2 1 cl lo (pm_fd F0 fs0) (pm_ms F0 fs0) ltac:(lia) ltac:(lia) ltac:(lia)
                  eq_refl eq_refl TPA ltac:(fold L0; unfold FUZZ_LIVE in *; lia) ltac:(rewrite Z.mul_1_l; unfold FUZZ_COST in *; lia)
                  ART2 MI2 (CO Σ m2 ST2 eq_refl) (UW _ RA1)) as K1.
    apply (cps_realizes bsegs _ _ _ c2 K1 ltac:(unfold entry_st; exact Hc2')). clear K1 Hc2'. intros c3 Hc3.
    destruct Hc3 as (Σ2 & C & HA3 & LV2 & FR2s & SP2 & CR2 & C0 & C16 & CT).
    destruct (unpackA Σ2 _ _ c3 HA3) as (ms3 & (m3 & RS3 & (ART3 & MI3 & WM3 & ST3) & PR3 & WR3 & AC3 & BY3) & HA3'). clear HA3.
    destruct RS3 as (e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11 & e12 & e13 & F2 & fc2 & ->).
    rewrite EU48 in ST3, PR3. rewrite Z.mul_1_l in *.
    rewrite (ret_pc_even FZ_RA1) in HA3' by (unfold FZ_RA1, e_fuzz; first [lia| reflexivity]).
    pose proof (fz_w2 usp gp (Z_to_bv 64 TP_A) e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 (Z_to_bv 64 d) s3 s4 s5 s6 s7 s8 s9 s10 s11 e10 e11 e12 e13 F2 fc2 m3 n cl C) as W3.
    lazymatch type of W3 with evt bsegs _ ?X =>
      assert (W3' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W3) end. clear W3.
    apply (cps_realizes bsegs _ _ _ c3 (evtA Σ2 F0 fs0 _ _ W3') HA3'). clear HA3'. intros c4 Hc4.
    destruct (unpackA Σ2 _ _ c4 Hc4) as (ms4 & -> & HA4). clear Hc4.
    
    pose proof (CAL Σ2 (PMfd F0 fs0) (Z_to_bv 64 FZ_RA2) (Z_to_bv 64 (usp + -48)) gp (Z_to_bv 64 TP_A) e0 e1 e2
                  (Z_to_bv 64 n) (Z_to_bv 64 cl) (Z_to_bv 64 1) (Z_to_bv 64 n) e4 e5 e6 e7 e8 e9 (Z_to_bv 64 C) s3 s4 s5 s6 s7 s8 s9 s10 s11 e10 e11 e12 e13
                  F2 fc2 m3 1 n lo (pm_fd F0 fs0) (pm_ms F0 fs0) ltac:(lia) ltac:(lia) ltac:(lia)
                  eq_refl eq_refl TPA ltac:(rewrite LV2; cbn [length]; fold L0; unfold FUZZ_LIVE in *; lia)
                  ltac:(rewrite Z.mul_1_l, CR2; unfold FUZZ_COST in *; lia)
                  ART3 MI3 (CO Σ2 m3 ST3 SP2) (UW _ RA2)) as K2.
    apply (cps_realizes bsegs _ _ _ c4 K2 ltac:(unfold entry_st; exact HA4)). clear K2 HA4. intros c5 Hc5.
    destruct Hc5 as (Σ3 & U & HA5 & LV3 & FR3s & SP3 & CR3 & U0 & U16 & UT).
    destruct (unpackA Σ3 _ _ c5 HA5) as (ms5 & (m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PR4 & WR4 & AC4 & BY4) & HA5'). clear HA5.
    destruct RS4 as (f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & f8 & f9 & f10 & f11 & f12 & f13 & F3 & fc3 & ->).
    rewrite EU48 in ST4, PR4. rewrite Z.mul_1_l in *.
    rewrite (ret_pc_even FZ_RA2) in HA5' by (unfold FZ_RA2, e_fuzz; first [lia| reflexivity]).
    assert (E3 : rt_live RT Σ3 = (U, n) :: (C, cl) :: L0) by (rewrite LV3, LV2; reflexivity).
    assert (DISJ : U + n <= C \/ C + cl <= U).
    { apply (af_live_disj RT AF Σ3 m4 U n C cl [] ((C, cl) :: L0) ART4 E3). left. reflexivity. }
    pose proof (fz_w3 usp gp (Z_to_bv 64 TP_A) f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 s3 s4 s5 s6 s7 s8 s9 s10 s11 f10 f11 f12 f13 F3 fc3 m4 n cl C U
                  ltac:(ul) ltac:(ul)) as W4.
    lazymatch type of W4 with evt bsegs _ ?X =>
      assert (W4' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W4) end. clear W4.
    apply (cps_realizes bsegs _ _ _ c5 (evtA Σ3 F0 fs0 _ _ W4') HA5'). clear HA5'. intros c6 Hc6.
    destruct (unpackA Σ3 _ _ c6 Hc6) as (ms6 & -> & HA6). clear Hc6.
    
    assert (P2 : forall q j, In (q, j) L0 -> In (q, j) (rt_live RT Σ2)) by (intros q j H; rewrite LV2; right; exact H).
    assert (P3 : forall q j, In (q, j) L0 -> In (q, j) (rt_live RT Σ3)) by (intros q j H; rewrite E3; right; right; exact H).
    assert (INC3 : In (C, cl) (rt_live RT Σ3)) by (rewrite E3; right; left; reflexivity).
    assert (INU3 : In (U, n) (rt_live RT Σ3)) by (rewrite E3; left; reflexivity).
    assert (QC : forall q j, In (q, j) L0 -> q <> C).
    { intros q j H. apply (live_base_ne Σ2 m3 C cl q j [] L0 ART3); [rewrite LV2; reflexivity| exact H| lia| exact (LIVEP q j H)]. }
    assert (QU : forall q j, In (q, j) L0 -> q <> U).
    { intros q j H. apply (live_base_ne Σ3 m4 U n q j [] ((C, cl) :: L0) ART4 E3); [right; exact H| lia| exact (LIVEP q j H)]. }
    
    assert (AF23 : agree_on (FKS L0 usp) m2 m3)
      by (eapply agree_of_pres; [exact PR3|]; intros x Hx; exact (FKS_client L0 L0 _ usp x (fun q j H => H) Hx)).
    assert (AF34 : agree_on (FKS L0 usp) m3 m4)
      by (eapply agree_of_pres; [exact PR4|]; intros x Hx; exact (FKS_client L0 _ _ usp x P2 Hx)).
    assert (AF24 := agree_trans _ _ _ _ AF23 AF34).
    assert (PAYIN : forall x, d <= x < d + n -> FKS L0 usp x).
    { intros x Hx. right; right. exists pp, pk. split; [exact PIN| lia]. }
    assert (STF : forall x, client_static x -> FKS L0 usp x) by (intros x Hx; right; left; exact Hx).
    assert (ZS4 : zh_statics m4 d n).
    { destruct ZS2 as (ZA & ZB). split.
      - apply (rw_cells_agree_nw bsegs m2 m4); [exact ZA|]. eapply agree_sub; [exact AF24|]. intros x Hx. apply STF.
        apply libfp_static. apply data_libfp. left. szlia Hx.
      - apply (rw_cells_agree_nw bsegs m2 m4); [exact ZB|]. eapply agree_sub; [exact AF24|]. intros x Hx. apply STF.
        apply libfp_static. apply data_libfp. right. szlia Hx. }
    assert (BYD2 : bytes_at bsegs m2 d bs).
    { apply (bytes_at_agree bsegs m m2 _ _ BYT). eapply agree_trans.
      - apply KEEP1. intros x Hx. pose proof (af_live_range RT AF Σ m pp pk ART0 PIN). ul.
      - apply KEEP2. intros x Hx HL. apply (live_apart Σ m pp pk x ART0 PIN); [left; exact (libfp_static x HL)| unfold n in *; lia]. }
    assert (BYD4 : bytes_at bsegs m4 d bs).
    { apply (bytes_at_agree bsegs m2 m4 _ _ BYD2). eapply agree_sub; [exact AF24|]. intros x Hx. apply PAYIN. unfold n. exact Hx. }
    destruct IOS as (g & GOT0 & GU0). change (ro_cells bsegs m SSP_GUARD [C8 g]) in GU0.
    assert (GU2 : ro_cells bsegs m2 SSP_GUARD [C8 g]).
    { apply (ro_cells_agree bsegs m m2); [exact GU0|]. eapply agree_trans.
      - apply KEEP1. intros x Hx. apply STAT1. apply guard_static. szlia Hx.
      - apply KEEP2. intros x Hx. apply guard_not_libfp. szlia Hx. }
    assert (GU4 : ro_cells bsegs m4 SSP_GUARD [C8 g]).
    { apply (ro_cells_agree bsegs m2 m4); [exact GU2|]. eapply agree_sub; [exact AF24|]. intros x Hx. apply STF.
      apply guard_static. szlia Hx. }
    assert (IOS4 : io_ssp m4) by (exists g; split; [exact (proj2 (af_got_lib RT AF Σ3 m4 ART4))| exact GU4]).
    assert (BYC4 : bytes_at bsegs m4 C (to_bytes (zrepeat 0 cl))).
    { rewrite to_bytes_zeros. apply (bytes_at_agree bsegs m3 m4 _ _ BY3). eapply agree_of_pres; [exact PR4|].
      intros x Hx. rewrite repeat_length, Z2Nat.id in Hx by lia. right; right; left. exists C, cl. split; [rewrite LV2; left; reflexivity| lia]. }
    assert (BYU4 : bytes_at bsegs m4 U (to_bytes (zrepeat 0 n))) by (rewrite to_bytes_zeros; exact BY4).
    assert (ENV4 : zh_env RT Σ3 m4 (Z_to_bv 64 (usp + -48)) lo).
    { unfold zh_env. rewrite EU48, SP3, SP2. split; [exact ART4|]. split; [exact MI4|]. split; [exact ST4|].
      split; [exact LO1|]. split; [ul|]. split; [ul|]. split; [exact SPM|]. split; [ul|]. split; [rewrite FR3s, FR2s; exact FRS| exact IOS4]. }
    assert (DINC : in_chunk (rt_live RT Σ3) d (zlength dz)).
    { rewrite ZLD. exists pp, pk. split; [exact (P3 pp pk PIN)| split; [exact PLO| unfold n; exact PHI]]. }
    assert (DC : d + zlength dz <= C \/ C + cl <= d).
    { rewrite ZLD. pose proof (af_live_disj RT AF Σ2 m3 C cl pp pk [] L0 ART3 ltac:(rewrite LV2; reflexivity) PIN). unfold n in *. lia. }
    assert (DU : d + zlength dz <= U \/ U + zlength dz <= d).
    { rewrite ZLD. pose proof (af_live_disj RT AF Σ3 m4 U n pp pk [] ((C, cl) :: L0) ART4 E3 ltac:(cbn [app In]; right; exact PIN)). unfold n in *. lia. }
    
    pose proof (TDEF Σ3 (PMfd F0 fs0) (Z_to_bv 64 FZ_RA3) (Z_to_bv 64 (usp + -48)) gp (Z_to_bv 64 TP_A) f0 f1 f2
                  (Z_to_bv 64 n) (Z_to_bv 64 cl) (Z_to_bv 64 C) (Z_to_bv 64 cl) f4 f5 f6 f7 f8 f9 (Z_to_bv 64 C) (Z_to_bv 64 U)
                  s4 s5 s6 s7 s8 s9 s10 s11 f10 f11 f12 f13 F3 fc3 m4 C cl d dz lo
                  (pm_fd F0 fs0) (pm_ms F0 fs0) eq_refl eq_refl TPA ltac:(rewrite ZLD; exact ZS4)
                  ltac:(unfold dz; rewrite to_bytes_unsigned; exact BYD4) (unsigned_bytes bs)
                  ltac:(rewrite ZLD; unfold ZH_MAX in *; lia) ltac:(rewrite ZLD; reflexivity) Hd DINC BYC4 C0 INC3 DC
                  ENV4 (LIB_libA m4 (LIB_loc m2 m4 LIB2 (agree_sub _ _ _ _ AF24 (fun x Hx => STF x (libfp_static x Hx)))))
                  ltac:(rewrite E3; cbn [length]; fold L0; unfold FUZZ_LIVE in *; lia)
                  ltac:(rewrite CR3, CR2; unfold FUZZ_COST in *; lia)) as TD.
    apply (cps_realizes bsegs _ _ _ c6 TD ltac:(unfold entry_st; exact HA6)). clear TD HA6. intros c7 Hc7.
    destruct Hc7 as (Σ4 & out & v4 & ETD & HA7 & LV4 & FR4s & SP4 & CR4).
    destruct (unpackA Σ4 _ _ c7 HA7) as (ms7 & (m5 & RS5 & (ART5 & MI5 & ST5) & PR5 & BYC5) & HA7'). clear HA7.
    destruct RS5 as (g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & F4 & fc4 & ->).
    rewrite EU48 in ST5, PR5.
    rewrite (ret_pc_even FZ_RA3) in HA7' by (unfold FZ_RA3, e_fuzz; first [lia| reflexivity]).
    pose proof (test_deflate_pure_len dz cl out ltac:(lia) ETD) as CLEN.
    assert (E4 : rt_live RT Σ4 = (U, n) :: (C, cl) :: L0) by (rewrite LV4, E3; reflexivity).
    assert (P4 : forall q j, In (q, j) L0 -> In (q, j) (rt_live RT Σ4)) by (intros q j H; rewrite E4; right; right; exact H).
    assert (INC4 : In (C, cl) (rt_live RT Σ4)) by (rewrite E4; right; left; reflexivity).
    assert (INU4 : In (U, n) (rt_live RT Σ4)) by (rewrite E4; left; reflexivity).
    assert (AF45 : agree_on (FKS L0 usp) m4 m5).
    { eapply agree_of_pres_fp; [exact PR5|]. intros x Hx. split; [exact (FKS_client L0 _ _ usp x P3 Hx)|].
      cbn [outside]. split; [| exact I].
      apply (FKS_not_blk Σ3 m4 L0 usp C cl x ART4 INC3 ltac:(rewrite SP3, SP2; exact HSP48)); [| exact Hx].
      intros q j HIn. exists [(U, n)], L0. split; [exact E3| right; exact HIn]. }
    assert (BYU5 : bytes_at bsegs m5 U (to_bytes (zrepeat 0 n))).
    { apply (bytes_at_agree bsegs m4 m5 _ _ BYU4). eapply agree_of_pres_fp; [exact PR5|].
      intros x Hx. rewrite to_bytes_zeros, repeat_length, Z2Nat.id in Hx by lia.
      split; [right; right; left; exists U, n; split; [exact INU3| lia]|]. cbn [outside].
      split; [lia| exact I]. }
    assert (AF25 := agree_trans _ _ _ _ AF24 AF45).
    assert (ZS5 : zh_statics m5 d n).
    { destruct ZS4 as (ZA & ZB). split.
      - apply (rw_cells_agree_nw bsegs m4 m5); [exact ZA|]. eapply agree_sub; [exact AF45|]. intros x Hx. apply STF.
        apply libfp_static. apply data_libfp. left. szlia Hx.
      - apply (rw_cells_agree_nw bsegs m4 m5); [exact ZB|]. eapply agree_sub; [exact AF45|]. intros x Hx. apply STF.
        apply libfp_static. apply data_libfp. right. szlia Hx. }
    assert (BYD5 : bytes_at bsegs m5 d bs).
    { apply (bytes_at_agree bsegs m4 m5 _ _ BYD4). eapply agree_sub; [exact AF45|]. intros x Hx. apply PAYIN. unfold n. exact Hx. }
    assert (GU5 : ro_cells bsegs m5 SSP_GUARD [C8 g]).
    { apply (ro_cells_agree bsegs m4 m5); [exact GU4|]. eapply agree_sub; [exact AF45|]. intros x Hx. apply STF.
      apply guard_static. szlia Hx. }
    assert (IOS5 : io_ssp m5) by (exists g; split; [exact (proj2 (af_got_lib RT AF Σ4 m5 ART5))| exact GU5]).
    assert (ENV5 : zh_env RT Σ4 m5 (Z_to_bv 64 (usp + -48)) lo).
    { unfold zh_env. rewrite EU48, SP4, SP3, SP2. split; [exact ART5|]. split; [exact MI5|]. split; [exact ST5|].
      split; [exact LO1|]. split; [ul|]. split; [ul|]. split; [exact SPM|]. split; [ul|]. split; [exact FR4s| exact IOS5]. }
    assert (AGIO5 : agree_on (in_ranges IO_FP) m m5).
    { eapply agree_trans; [apply KEEP1; intros x Hx; exact (STAT1 x (io_static x Hx))|].
      eapply agree_trans; [apply KEEP2; intros x Hx HL; exact (libfp_not_io x HL Hx)|].
      eapply agree_sub; [exact AF25|]. intros x Hx. apply STF. exact (io_static x Hx). }
    assert (ERR5 : ERR_rep m5) by exact (ERR_loc m m5 ERR0 AGIO5).
    pose proof (fz_w4 usp gp (Z_to_bv 64 TP_A) g0 g1 g2 v4 g3 g4 g5 g6 g7 g8 g9 s4 s5 s6 s7 s8 s9 s10 s11 g10 g11 g12 g13 F4 fc4 m5 n cl C U) as W5.
    lazymatch type of W5 with evt bsegs _ ?X =>
      assert (W5' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W5) end. clear W5.
    apply (cps_realizes bsegs _ _ _ c7 (evtA Σ4 F0 fs0 _ _ W5') HA7'). clear HA7'. intros c8 Hc8.
    destruct (unpackA Σ4 _ _ c8 Hc8) as (ms8 & -> & HA8). clear Hc8.
    
    assert (HM : harness_msg dz = test_inflate_stderr za dz out n cl)
      by (unfold dz, n, cl; apply harness_inrange; [exact GOOD| exact ETD]).
    rewrite HM.
    pose proof (TINF Σ4 F0 fs0 (Z_to_bv 64 FZ_RA4) (Z_to_bv 64 (usp + -48)) gp (Z_to_bv 64 TP_A) g0 g1 g2
                  (Z_to_bv 64 n) (Z_to_bv 64 cl) (Z_to_bv 64 C) (Z_to_bv 64 cl) (Z_to_bv 64 U) (Z_to_bv 64 n) g6 g7 g8 g9
                  (Z_to_bv 64 C) (Z_to_bv 64 U) s4 s5 s6 s7 s8 s9 s10 s11 g10 g11 g12 g13 F4 fc4 m5 C cl U d dz out lo
                  FD eq_refl eq_refl eq_refl ltac:(rewrite ZLD; reflexivity) TPA ltac:(rewrite ZLD; exact ZS5)
                  ltac:(unfold dz; rewrite to_bytes_unsigned; exact BYD5) (unsigned_bytes bs)
                  ltac:(rewrite ZLD; unfold ZH_MAX in *; lia) ltac:(rewrite ZLD; reflexivity) Hd
                  ltac:(rewrite ZLD; exists pp, pk; split; [exact (P4 pp pk PIN)| split; [exact PLO| unfold n; exact PHI]])
                  BYC5 CLEN C0 INC4 ltac:(rewrite ZLD; exact BYU5) U0 ltac:(rewrite ZLD; exact INU4)
                  DC DU ltac:(rewrite ZLD; lia) ERR5 ENV5
                  ltac:(rewrite unsigned_lit by (unfold FZ_RA4, e_fuzz; lia); exact SITE1)
                  ltac:(rewrite unsigned_lit by (unfold FZ_RA4, e_fuzz; lia); exact SITE2)
                  ltac:(rewrite EU48, unsigned_lit by lia; lia)
                  ltac:(rewrite E4; cbn [length]; fold L0; unfold LIVE_MAX, FUZZ_LIVE in *; lia)
                  ltac:(rewrite CR3, CR2 in CR4; unfold FUZZ_COST in *; lia)) as TI.
    rewrite ZLD in TI.
    apply (TI T c8 ltac:(unfold entry_st; exact HA8)). clear TI HA8. intros c9 Hc9.
    destruct Hc9 as (Σ5 & lk & v5 & HA9 & LV5 & LK & FR5s & SP5 & CR5).
    destruct (unpackA Σ5 _ _ c9 HA9) as (ms9 & (m6 & RS6 & (ART6 & MI6 & ST6) & PR6 & ERR6 & OUT6) & HA9'). clear HA9.
    destruct RS6 as (h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & F5 & fc5 & ->).
    rewrite EU48 in ST6, PR6.
    rewrite (ret_pc_even FZ_RA4) in HA9' by (unfold FZ_RA4, e_fuzz; first [lia| reflexivity]).
    assert (E5 : rt_live RT Σ5 = lk ++ (U, n) :: (C, cl) :: L0) by (rewrite LV5, E4; reflexivity).
    assert (P5 : forall q j, In (q, j) L0 -> In (q, j) (rt_live RT Σ5)) by (intros q j H; rewrite LV5; apply in_or_app; right; exact (P4 q j H)).
    assert (INC5 : In (C, cl) (rt_live RT Σ5)) by (rewrite LV5; apply in_or_app; right; exact INC4).
    assert (INU5 : In (U, n) (rt_live RT Σ5)) by (rewrite LV5; apply in_or_app; right; exact INU4).
    assert (AF56 : agree_on (FK L0 usp) m5 m6).
    { eapply agree_of_pres_fp; [exact PR6|]. intros x Hx. split; [exact (FKS_client L0 _ _ usp x P4 (FK_FKS _ _ _ Hx))|].
      cbn [app outside].
      pose proof (FK_not_io Σ4 m5 L0 usp x ART5 P4 SG48 Hx) as HO. split; [| exact HO].
      apply (FKS_not_blk Σ4 m5 L0 usp U n x ART5 INU4 ltac:(rewrite SP4, SP3, SP2; exact HSP48)); [| exact (FK_FKS _ _ _ Hx)].
      intros q j HIn. exists [], ((C, cl) :: L0). split; [exact E4| right; exact HIn]. }
    pose proof (fz_w5 usp gp (Z_to_bv 64 TP_A) h0 h1 h2 v5 h3 h4 h5 h6 h7 h8 h9 s4 s5 s6 s7 s8 s9 s10 s11 h10 h11 h12 h13 F5 fc5 m6 n cl C U) as W6.
    lazymatch type of W6 with evt bsegs _ ?X =>
      assert (W6' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W6) end. clear W6.
    apply (cps_realizes bsegs _ _ _ c9 (evtA Σ5 F0 fs0 _ _ W6') HA9'). clear HA9'. intros c10 Hc10.
    destruct (unpackA Σ5 _ _ c10 Hc10) as (ms10 & -> & HA10). clear Hc10.
    
    pose proof (FRE Σ5 (PMfd F0 fs0) (Z_to_bv 64 FZ_RA5) (Z_to_bv 64 (usp + -48)) gp (Z_to_bv 64 TP_A) h0 h1 h2
                  (Z_to_bv 64 n) (Z_to_bv 64 cl) (Z_to_bv 64 C) h3 h4 h5 h6 h7 h8 h9 (Z_to_bv 64 C) (Z_to_bv 64 U) s4 s5 s6 s7 s8 s9 s10 s11 h10 h11 h12 h13
                  F5 fc5 m6 C cl lo (pm_fd F0 fs0) (pm_ms F0 fs0) INC5 eq_refl TPA ART6 MI6
                  (CO Σ5 m6 ST6 ltac:(rewrite SP5, SP4, SP3, SP2; reflexivity)) (UW _ RA5)) as K5.
    apply (cps_realizes bsegs _ _ _ c10 K5 ltac:(unfold entry_st; exact HA10)). clear K5 HA10. intros c11 Hc11.
    destruct Hc11 as (Σ6 & v6 & HA11 & LV6 & FR6s & SP6 & CR6).
    destruct (unpackA Σ6 _ _ c11 HA11) as (ms11 & (m7 & RS7 & (ART7 & MI7 & ST7) & PR7) & HA11'). clear HA11.
    destruct RS7 as (i0 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & i8 & i9 & i10 & i11 & i12 & i13 & F6 & fc6 & ->).
    rewrite EU48 in ST7, PR7.
    rewrite (ret_pc_even FZ_RA5) in HA11' by (unfold FZ_RA5, e_fuzz; first [lia| reflexivity]).
    assert (POS5 : forall q j, In (q, j) (lk ++ [(U, n)] ++ L0) -> 0 < j).
    { intros q j H. apply in_app_or in H. destruct H as [H|H]; [exact (proj2 LK q j H)|].
      destruct H as [E|H]; [injection E as <- <-; lia| exact (LIVEP q j H)]. }
    assert (E5' : rt_live RT Σ5 = (lk ++ [(U, n)]) ++ (C, cl) :: L0) by (rewrite E5, <- !app_assoc; reflexivity).
    assert (E6 : rt_live RT Σ6 = lk ++ (U, n) :: L0).
    { rewrite LV6, E5'. rewrite live_remove_mid; [rewrite <- !app_assoc; reflexivity|].
      intros q j H. apply (live_base_ne Σ5 m6 C cl q j _ _ ART6 E5' H); [lia|]. apply (POS5 q j). rewrite <- !app_assoc in H. exact H. }
    assert (P6 : forall q j, In (q, j) L0 -> In (q, j) (rt_live RT Σ6)) by (intros q j H; rewrite E6; apply in_or_app; right; right; exact H).
    assert (INU6 : In (U, n) (rt_live RT Σ6)) by (rewrite E6; apply in_or_app; right; left; reflexivity).
    assert (AF67 : agree_on (FK L0 usp) m6 m7)
      by (eapply agree_of_pres; [exact PR7|]; intros x Hx; exact (FKS_client L0 _ _ usp x P6 (FK_FKS _ _ _ Hx))).
    pose proof (fz_w6 usp gp (Z_to_bv 64 TP_A) i0 i1 i2 v6 i3 i4 i5 i6 i7 i8 i9 s4 s5 s6 s7 s8 s9 s10 s11 i10 i11 i12 i13 F6 fc6 m7 n cl C U) as W7.
    lazymatch type of W7 with evt bsegs _ ?X =>
      assert (W7' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W7) end. clear W7.
    apply (cps_realizes bsegs _ _ _ c11 (evtA Σ6 F0 fs0 _ _ W7') HA11'). clear HA11'. intros c12 Hc12.
    destruct (unpackA Σ6 _ _ c12 Hc12) as (ms12 & -> & HA12). clear Hc12.
    
    pose proof (FRE Σ6 (PMfd F0 fs0) (Z_to_bv 64 FZ_RA6) (Z_to_bv 64 (usp + -48)) gp (Z_to_bv 64 TP_A) i0 i1 i2
                  (Z_to_bv 64 n) (Z_to_bv 64 cl) (Z_to_bv 64 U) i3 i4 i5 i6 i7 i8 i9 (Z_to_bv 64 C) (Z_to_bv 64 U) s4 s5 s6 s7 s8 s9 s10 s11 i10 i11 i12 i13
                  F6 fc6 m7 U n lo (pm_fd F0 fs0) (pm_ms F0 fs0) INU6 eq_refl TPA ART7 MI7
                  (CO Σ6 m7 ST7 ltac:(rewrite SP6, SP5, SP4, SP3, SP2; reflexivity)) (UW _ RA6)) as K6.
    apply (cps_realizes bsegs _ _ _ c12 K6 ltac:(unfold entry_st; exact HA12)). clear K6 HA12. intros c13 Hc13.
    destruct Hc13 as (Σ7 & v7 & HA13 & LV7 & FR7s & SP7 & CR7).
    destruct (unpackA Σ7 _ _ c13 HA13) as (ms13 & (m8 & RS8 & (ART8 & MI8 & ST8) & PR8) & HA13'). clear HA13.
    destruct RS8 as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & F7 & fc7 & ->).
    rewrite EU48 in ST8, PR8.
    rewrite (ret_pc_even FZ_RA6) in HA13' by (unfold FZ_RA6, e_fuzz; first [lia| reflexivity]).
    assert (E7 : rt_live RT Σ7 = lk ++ L0).
    { rewrite LV7, E6. apply live_remove_mid. intros q j H. apply (live_base_ne Σ6 m7 U n q j _ _ ART7 E6 H); [lia|].
      apply (POS5 q j). apply in_app_or in H. apply in_or_app. destruct H as [H|H]; [left; exact H| right; right; exact H]. }
    assert (P7 : forall q j, In (q, j) L0 -> In (q, j) (rt_live RT Σ7)) by (intros q j H; rewrite E7; apply in_or_app; right; exact H).
    assert (AF78 : agree_on (FK L0 usp) m7 m8)
      by (eapply agree_of_pres; [exact PR8|]; intros x Hx; exact (FKS_client L0 _ _ usp x P7 (FK_FKS _ _ _ Hx))).
    assert (AF58 : agree_on (FK L0 usp) m5 m8).
    { eapply agree_trans; [exact AF56|]. eapply agree_trans; [exact AF67| exact AF78]. }
    assert (AF28 : agree_on (FK L0 usp) m2 m8).
    { eapply agree_trans; [eapply agree_sub; [exact AF25| intros x Hx; exact (FK_FKS _ _ _ Hx)]| exact AF58]. }
    assert (FR8 : fz_frame m8 usp j0 s3 s2 s1 s0 ra).
    { unfold fz_frame in *. apply (rw_cells_agree_nw bsegs m2 m8); [exact FR2|]. eapply agree_sub; [exact AF28|].
      intros x Hx. left. cbn in Hx. ul. }
    
    pose proof (fz_ret_walk usp (Z_to_bv 64 FZ_RA6) gp (Z_to_bv 64 TP_A) k0 k1 k2 (Z_to_bv 64 n) (Z_to_bv 64 cl) v7 k3 k4 k5 k6 k7 k8 k9
                  (Z_to_bv 64 C) (Z_to_bv 64 U) s4 s5 s6 s7 s8 s9 s10 s11 k10 k11 k12 k13 s3 s2 s1 s0 ra F7 fc7 m8 j0 lo
                  ST8 LOS ltac:(ul) SP16 ltac:(ul) FR8 MI8) as W8.
    lazymatch type of W8 with evt bsegs _ ?X =>
      assert (W8' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W8) end. clear W8.
    apply (cps_realizes bsegs _ _ _ c13 (evtA Σ7 F0 fs0 _ _ W8') HA13'). clear HA13'. intros c14 Hc14.
    destruct (unpackA Σ7 _ _ c14 Hc14) as (ms14 & (-> & ST9) & HA14). clear Hc14.
    
    assert (AGIO68 : agree_on (in_ranges IO_FP) m6 m8).
    { eapply agree_trans; [exact (pres_static _ _ _ _ _ _ PR7 io_static)| exact (pres_static _ _ _ _ _ _ PR8 io_static)]. }
    apply Hk. exists Σ7, lk. split.
    + eapply conseqA; [exact HA14|]. intros ms <-. exists m8.
      split; [do 16 eexists; reflexivity|].
      split; [split; [exact ART8| split; [exact MI8| exact ST9]]|].
      split.
      { intros a HA HO. pose proof (outside_app_l _ _ _ HO) as HOL. pose proof (outside_app_r _ _ _ HO) as HOI.
        assert (FKa : FK L0 usp (bv_unsigned a)).
        { destruct HA as [H|[H|[H|[(f & k & HIn & _)|(f & k & HIn & _)]]]].
          - left. lia.
          - right; left. split; [exact H| exact (not_in_of_outside _ _ HOI)].
          - right; right. exact H.
          - rewrite FRS in HIn. destruct HIn.
          - rewrite FRS in HIn. destruct HIn. }
        rewrite (AF28 _ FKa).
        pose proof (KEEP2 (fun x => outside LIB_FP x) (fun x Hx HL => not_in_of_outside _ _ Hx HL)) as AG12.
        rewrite (AG12 a HOL). apply MU1. cbn [outside]. split; [exact (NOTFR _ HA)| exact I]. }
      split.
      { exact (LIB_loc m2 m8 LIB2 (agree_sub _ _ _ _ AF28
                 (fun x Hx => or_intror (or_introl (conj (libfp_static x Hx) (libfp_not_io x Hx)))))). }
      split; [exact (ERR_loc m6 m8 ERR6 AGIO68)|].
      intros so HO. apply (OUT_loc so m6 m8); [| exact AGIO68]. apply OUT6. apply (OUT_loc so m m5 HO AGIO5).
    + split; [rewrite E7; reflexivity|].
      split; [exact LK|].
      split; [rewrite FR7s, FR6s; exact FR5s|].
      split; [rewrite SP7, SP6, SP5, SP4, SP3, SP2; reflexivity|].
      rewrite CR7, CR6. rewrite CR3, CR2 in CR4. unfold FUZZ_COST in *. lia.
Qed.

End FuzzCPS.
