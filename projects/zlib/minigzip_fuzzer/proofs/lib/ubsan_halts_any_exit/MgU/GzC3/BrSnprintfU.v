(** * GzC3.BrSnprintf — snprintf's two callee contracts on the instance (              , 2026-10-20)
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
(*         (TL 06:37Z item 3, 2026-11-04): ported to minigzip's UBSan image MU by                    usegs,
   gzio_callee_pc_u,        's MgU twins of the image-bound modules, GzU's UCallees / UGzLibP cspecs.  NEW. *)
(* reloc_lits: moved to the unpatched link (inv3) *)

    [br_snprintf1]: [GzU.UCallees.snprintf1_cspec] (gz_open's snprintf(path, n, "%s", path)) and [br_snprintf3]:
    [GzP.GzLibP.snprintf3_cspec] (gz_error's snprintf(msg, n, "%s%s%s", path, ": ", msg)), at GzEnv's [genv] /
    [gframe], from port-large's [P.F_snprintf_sn.snprintf_s_proof] / [snprintf_sss_proof] (musl's snprintf at
    0x28cb4, whose post is vsnprintf's).
    - The destination is an owned block (MgU.GzInst.GzEnv.g_owned_cells): below lo, 16-aligned, below the image or above it.
    - Each string lies where [str_home] says: in an owned block, whose group's region ends 4096-aligned at or below
      lo (MgU.GzInst.GzEnv.g_owned_region); in rodata, below 0x2f000; or at or above sp.  With its NUL word's tail
      ([str_slack]) that is printf's [arg_ok], and [arg_off] against the destination.
    - The format is the rodata literal the cspec names; the canary is mallocng's ([MgU.P.Drv_kit.RHEAP_ssp]).
    - After: snprintf wrote only its frames and the destination, so [genv] and [gframe] come back by
      [MgU.GzInst.GzEnv.g_own_write]; the other owned blocks are kept, since they miss the destination (MgU.GzInst.GzMem.heap_apart).
    The stack budget: [SNP_DEPTH] (5936) at most [cstk CSnprintf]. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling SysStep Nodes ITree Exec Decode Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Prelim PrintfModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Layout Printf_lib Drv_kit F_vfprintf F_printf_iface F_vsnprintf_sn F_snprintf_sn.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzOpenP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UGzLibP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require UCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzBridgesF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv GzMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* Byte addresses                                                            *)
(* ------------------------------------------------------------------------- *)

(** The next 8-aligned address after [e] is at most any 8-aligned bound at or above [e]. *)
Lemma snp_align_le : forall e X, e <= X -> X mod 8 = 0 -> e + (- e) mod 8 <= X.
Proof. intros e X H HX. lia. Qed.

(** Read-only bytes lie in the image's first two segments, from 0x10000. *)
Lemma ro_addr_high : forall a, 0 <= a < 2 ^ 64 -> ro_addr usegs (wa a) = true -> 0x10000 <= a.
Proof.
  intros a Ha H. unfold ro_addr in H. rewrite wa_unsigned in H by lia.
  destruct (find_segment usegs a 1) as [seg|] eqn:F; [| discriminate H].
  destruct (find_segment_spec _ _ _ _ F) as (Hin & H1 & H2).
  unfold usegs, Tgt_minigzip_fuzzer_ubsan.M.loaded_segments, Tgt_minigzip_fuzzer_ubsan_loaded_segments in Hin.
  cbn [In] in Hin.
  destruct Hin as [<- | [<- | [<- | [<- | []]]]];
    first [ vm_compute in H; discriminate H
          | cbv [Tgt_minigzip_fuzzer_ubsan_segment_000 Tgt_minigzip_fuzzer_ubsan_segment_001 seg_base seg_size
                 Z.of_N] in H1, H2; lia ].
Qed.

(** ... and below 0x2f000, the end of MU's r-x segment (GzBridgesF's [ro_addr_low] at MU). *)
Lemma ro_addr_low : forall a, 0 <= a < 2 ^ 64 -> ro_addr usegs (wa a) = true -> a < (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z).
Proof.
  intros a Ha H. unfold ro_addr in H. rewrite wa_unsigned in H by lia.
  destruct (find_segment usegs a 1) as [seg|] eqn:F; [| discriminate H].
  destruct (find_segment_spec _ _ _ _ F) as (Hin & H1 & H2).
  unfold usegs, Tgt_minigzip_fuzzer_ubsan.M.loaded_segments, Tgt_minigzip_fuzzer_ubsan_loaded_segments in Hin.
  cbn [In] in Hin.
  destruct Hin as [<- | [<- | [<- | [<- | []]]]];
    first [ vm_compute in H; discriminate H
          | cbv [Tgt_minigzip_fuzzer_ubsan_segment_000 Tgt_minigzip_fuzzer_ubsan_segment_001 seg_base seg_size
                 Z.of_N] in H1, H2; lia ].
Qed.

(** A C string in rodata lies in [0x10000, 0x2f000), its NUL too. *)
Lemma ro_str_range : forall P bs, ro_bytes usegs P (gz_bytes (bs ++ [0])) -> 0 <= P < 2 ^ 64 ->
  (zlen bs < 2 ^ 32 \/ P + zlen bs + 1 <= 2 ^ 64) ->
  0x10000 <= P /\ P + zlen bs + 1 <= (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z).
Proof.
  intros P bs H HP HL. unfold zlen in *.
  assert (E0 : exists b0, nth_error (gz_bytes (bs ++ [0])) 0 = Some b0).
  { unfold gz_bytes. rewrite map_app. destruct bs as [|c bs']; cbn; eexists; reflexivity. }
  destruct E0 as (b0 & E0). destruct (ro_bytes_nth usegs _ _ _ _ H E0) as [_ R0].
  pose proof (ro_addr_high (P + Z.of_nat 0) ltac:(lia) R0) as L0.
  pose proof (ro_addr_low (P + Z.of_nat 0) ltac:(lia) R0) as L1.
  assert (E1 : nth_error (gz_bytes (bs ++ [0])) (length bs) = Some (Z_to_bv 8 0)).
  { unfold gz_bytes. rewrite map_app, nth_error_app2 by (rewrite length_map; lia).
    rewrite length_map, Nat.sub_diag. reflexivity. }
  destruct (ro_bytes_nth usegs _ _ _ _ H E1) as [_ R1].
  apply ro_addr_low in R1; [lia| lia].
Qed.

(** [ro_bytes] reads through [wa], so it holds at any address with the same residue. *)
Lemma ro_bytes_mod : forall bs a a', a mod 2 ^ 64 = a' mod 2 ^ 64 -> ro_bytes usegs a bs -> ro_bytes usegs a' bs.
Proof.
  induction bs as [|b bs IH]; intros a a' E H; cbn in *; [exact I|].
  destruct H as [[H1 H2] H3].
  assert (W : wa a = wa a') by (apply bv_eq; unfold wa; rewrite !unsigned_lit_wrap; exact E).
  split; [split; [rewrite <- W; exact H1| rewrite <- W; exact H2]|].
  apply (IH (a + 1)); [| exact H3]. rewrite Zplus_mod, E, <- Zplus_mod. reflexivity.
Qed.

(** A format literal the cspec names: at its address modulo 2^64, in rodata, readable. *)
Lemma snp_fmt : forall m Fm fmt, mem_inv usegs m -> ro_bytes usegs Fm (gz_bytes (fmt ++ [0])) -> zlen fmt < 2 ^ 32 ->
  bytes_at usegs m (Fm mod 2 ^ 64) (gz_bytes (fmt ++ [0])) /\ 0x10000 <= Fm mod 2 ^ 64
  /\ Fm mod 2 ^ 64 + zlen fmt + 1 <= (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) /\ wz Fm = Z_to_bv 64 (Fm mod 2 ^ 64).
Proof.
  intros m Fm fmt MI H HL.
  assert (HA : 0 <= Fm mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
  apply (ro_bytes_mod _ Fm (Fm mod 2 ^ 64)) in H; [| rewrite Z.mod_mod by lia; reflexivity].
  destruct (ro_str_range _ _ H HA (or_introl HL)) as [R0 R1].
  split; [| split; [exact R0| split; [exact R1|]]].
  - apply ro_bytes_at; [exact MI| lia| | exact H].
    unfold gz_bytes, zlen in *. rewrite length_map, length_app. cbn [length]. lia.
  - apply bv_eq. rewrite !unsigned_lit_wrap. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(* ------------------------------------------------------------------------- *)
(* Where the blocks and the strings lie                                      *)
(* ------------------------------------------------------------------------- *)

(** Another owned block lies below lo and misses the destination block [(q, n)]. *)
Lemma snp_owned_apart : forall c s m O1 q n O2 sp tp lo b,
  genv c s m (O1 ++ (q, n) :: O2) sp tp lo -> In b (oblocks (O1 ++ O2)) ->
  blk_addr b + blk_size b <= lo /\ (gaddr q + n <= blk_addr b \/ blk_addr b + blk_size b <= gaddr q).
Proof.
  intros c s m O1 q n O2 sp tp lo b E Hb.
  assert (HbO : In b (oblocks (O1 ++ (q, n) :: O2) ++ cl_LB c)).
  { apply in_or_app; left. unfold oblocks in *. apply in_map_iff in Hb as (o & <- & Ho). apply in_map.
    apply in_app_or in Ho. apply in_or_app. destruct Ho as [Ho|Ho]; [left; exact Ho| right; right; exact Ho]. }
  destruct (genv_block c s m _ sp tp lo b E HbO) as (_ & _ & B2 & _).
  split; [exact B2|].
  pose proof (g_perm c s m _ ((q, n) :: O1 ++ O2) sp tp lo (Permutation_sym (Permutation_middle _ _ _)) E) as E'.
  pose proof (genv_RHEAP _ _ _ _ _ _ _ E') as HP'.
  exact (heap_apart (gs_p s) (oblock (q, n)) (oblocks (O1 ++ O2) ++ cl_LB c) m HP' b
           ltac:(apply in_or_app; left; exact Hb)).
Qed.

(** A string where [str_home] puts it, with the destination block [(q, n)] owned: positive, below lo (with its
    NUL word) or at or above sp, and apart from the destination's first byte. *)
Lemma snp_str_place : forall c s m O1 q n O2 sp tp lo P bs,
  genv c s m (O1 ++ (q, n) :: O2) sp tp lo -> 1 <= n ->
  str_home gaddr sp (O1 ++ O2) P bs -> bytes_at usegs m P (gz_bytes (bs ++ [0])) ->
  0 < P
  /\ (P + zlen bs + 1 + (- (P + zlen bs + 1)) mod 8 <= lo \/ bv_unsigned sp <= P)
  /\ (P + zlen bs + 1 + (- (P + zlen bs + 1)) mod 8 <= gaddr q \/ gaddr q + 1 <= P).
Proof.
  intros c s m O1 q n O2 sp tp lo P bs E Hn H HB.
  pose proof (bytes_at_bound _ _ _ _ HB) as BB. unfold gz_bytes in BB. rewrite length_map, length_app in BB.
  cbn [length] in BB.
  pose proof E as (_ & _ & _ & SPB & B62 & _ & LOSP & LOC & LOG & _).
  unfold MgU.P.Layout.GLOBALS_TOP in LOG.
  assert (Hq : In (q, n) (O1 ++ (q, n) :: O2)) by (apply in_or_app; right; left; reflexivity).
  destruct (genv_block c s m _ sp tp lo (oblock (q, n)) E ltac:(apply in_or_app; left; apply in_map; exact Hq))
    as (Q0 & Q1 & Q2 & Q3).
  change (blk_addr (oblock (q, n))) with (gaddr q) in Q0, Q2, Q3. change (blk_size (oblock (q, n))) with n in Q1, Q2, Q3.
  pose proof (proj1 (Forall_forall _ _) (g_owned_align c s m _ sp tp lo E) (gaddr q, gaddr q + n)
                (in_map (fun pn => (gaddr (fst pn), gaddr (fst pn) + snd pn)) _ _ Hq)) as QA.
  cbn [fst] in QA. unfold zlen in *.
  destruct H as [(p & n' & Hin & Ep & Hn') | [Hro | Hsp]].
  - (* in an owned block *)
    assert (HinO : In (p, n') (O1 ++ (q, n) :: O2)).
    { apply in_app_or in Hin. apply in_or_app. destruct Hin as [H|H]; [left; exact H| right; right; exact H]. }
    destruct (g_owned_region c s m _ sp tp lo (oblock (p, n')) E ltac:(apply in_map; exact HinO))
      as (base & R & _ & LOB & HIB & BZ & BA & RA & BLO & B4K & _).
    destruct (snp_owned_apart c s m O1 q n O2 sp tp lo (oblock (p, n')) E ltac:(apply in_map; exact Hin))
      as (_ & AP).
    change (blk_addr (oblock (p, n'))) with (gaddr p) in LOB, HIB, AP. change (blk_size (oblock (p, n'))) with n' in HIB, BZ, AP.
    unfold zlen in Hn'.
    split; [lia|]. split; [left; lia|]. lia.
  - (* in rodata *)
    destruct (ro_str_range P bs Hro ltac:(lia) ltac:(unfold zlen; lia)) as [R0 R1]. unfold zlen in R1.
    split; [lia|]. split; [left; lia|]. lia.
  - (* in the caller's frame *)
    split; [lia|]. split; [right; exact Hsp|]. right. lia.
Qed.

(** A string's [arg_ok] (printf's %s argument) and [arg_off] (apart from the destination's first byte), from where
    the cspec puts it. *)
Lemma snp_str_arg : forall c s m O1 q n O2 sp tp lo P bs,
  genv c s m (O1 ++ (q, n) :: O2) sp tp lo -> 1 <= n -> lo <= bv_unsigned sp - MgU.P.F_snprintf_sn.SNP_DEPTH ->
  cstr usegs m P bs -> str_home gaddr sp (O1 ++ O2) P bs -> str_slack m P bs ->
  MgU.P.F_printf_iface.arg_ok (bv_unsigned sp - 80 - 304) (bv_unsigned sp - 80 - 304 - 352) 80 m lo (bv_unsigned sp)
    (bv_unsigned sp - 80 - 304 - MgU.P.F_vfprintf.VF_FRAME) (wz P) (PrintfModel.PA_s bs)
  /\ MgU.P.F_vsnprintf_sn.arg_off (gaddr q) (wz P) (PrintfModel.PA_s bs).
Proof.
  intros c s m O1 q n O2 sp tp lo P bs E Hn Hlo [HB HF] HH (sl & HS & HK).
  destruct (snp_str_place c s m O1 q n O2 sp tp lo P bs E Hn HH HB) as (HP & HW & HD).
  pose proof (bytes_at_bound _ _ _ _ HB) as BB. unfold gz_bytes in BB. rewrite length_map, length_app in BB.
  cbn [length] in BB.
  pose proof E as (_ & _ & _ & SPB & B62 & _ & LOSP & LOC & LOG & _).
  unfold MgU.P.F_snprintf_sn.SNP_DEPTH, MgU.P.F_vsnprintf_sn.VSN_DEPTH, MgU.P.F_printf_iface.VF_DEPTH in Hlo.
  unfold MgU.P.F_vfprintf.VF_FRAME.
  assert (Hk : 0 <= (- (P + zlen bs + 1)) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  split.
  - cbn [MgU.P.F_printf_iface.arg_ok].
    exists (firstn (Z.to_nat ((- (P + zlen bs + 1)) mod 8)) sl).
    rewrite unsigned_lit by (unfold zlen in *; lia).
    assert (LF : length (firstn (Z.to_nat ((- (P + zlen bs + 1)) mod 8)) sl)
                 = Z.to_nat ((- (P + zlen bs + 1)) mod 8)) by (rewrite length_firstn; lia).
    split.
    { replace (MgU.P.Printf_lib.zb bs ++ Z_to_bv 8 0 :: firstn (Z.to_nat ((- (P + zlen bs + 1)) mod 8)) sl)
        with (gz_bytes (bs ++ [0]) ++ firstn (Z.to_nat ((- (P + zlen bs + 1)) mod 8)) sl)
        by (unfold gz_bytes, MgU.P.Printf_lib.zb; rewrite map_app, <- app_assoc; reflexivity).
      apply (proj2 (bytes_at_app _ _ _ _ _)). split; [exact HB|].
      rewrite <- (firstn_skipn (Z.to_nat ((- (P + zlen bs + 1)) mod 8)) sl) in HS.
      apply (proj1 (bytes_at_app _ _ _ _ _)) in HS.
      replace (P + Z.of_nat (length (gz_bytes (bs ++ [0])))) with (P + zlen bs + 1)
        by (unfold gz_bytes, zlen; rewrite length_map, length_app; cbn [length]; lia).
      exact (proj1 HS). }
    split; [exact HF|].
    unfold Prelim.zlength. rewrite LF. unfold zlen in *.
    repeat split; lia.
  - cbn [MgU.P.F_vsnprintf_sn.arg_off]. rewrite unsigned_lit by (unfold zlen in *; lia).
    unfold Prelim.zlength, zlen in *. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* After snprintf                                                            *)
(* ------------------------------------------------------------------------- *)

(** The first [k + 1] bytes of a cell list [CB k bs; C1 b; ...] as an array. *)
Lemma snp_u8arr_head : forall m A k bs b rest, rw_cells usegs m A (CB k bs :: C1 b :: rest) -> length bs = k ->
  u8arr usegs m A (bs ++ [b]).
Proof.
  intros m A k bs b rest [[W B] (WA0 & WA1 & WR)] HL. cbn [cells_bytes cbytes app] in B.
  cbn [cells_size csize] in WA1, WR.
  replace (bs ++ b :: cells_bytes rest) with ((bs ++ [b]) ++ cells_bytes rest) in B
    by (rewrite <- app_assoc; reflexivity).
  apply (proj1 (bytes_at_app _ _ _ _ _)) in B. destruct B as [B _].
  split; [exact B|]. rewrite length_app. cbn [length].
  split; [lia|]. split; [lia|]. intros i Hi. apply WR. lia.
Qed.

(** vsnprintf's post, at the instance: [genv] and [gframe] again, the other owned blocks kept, the count in a0 and
    the text with its NUL at the destination. *)
Lemma snp_gz_post : forall c s m O1 q n O2 sp tp lo ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F jd out r ms',
  genv c s m (O1 ++ (q, n) :: O2) sp tp lo -> Prelim.zlength out + 1 <= n -> r = Prelim.zlength out ->
  MgU.P.F_vsnprintf_sn.vsnprintf_sn_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F out r (gaddr q) n jd lo
    rr_guard m ms' ->
  gz_post usegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] (fp_of gaddr (O1 ++ O2))
    (fun _ => O1 ++ (q, n) :: O2)
    (fun r' _ m' a0' => a0' = wz r' /\ u8arr usegs m' (gaddr q) (gz_bytes (out ++ [0]))) r s ms'.
Proof.
  intros c s m O1 q n O2 sp tp lo ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F jd out r ms' E HN Er POST.
  destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & Ft & fc' & m' & -> & MU & WM
                    & MI' & FRM' & _ & _ & DST & _).
  assert (HinQ : In (gaddr q, gaddr q + n) (fp_of gaddr (O1 ++ (q, n) :: O2))).
  { assert (Hq : In (q, n) (O1 ++ (q, n) :: O2)) by (apply in_or_app; right; left; reflexivity).
    exact (in_map (fun pn => (gaddr (fst pn), gaddr (fst pn) + snd pn)) _ _ Hq). }
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of gaddr (O1 ++ (q, n) :: O2)) m m').
  { eapply munch_weaken; [| exact MU]. intros x [H1 H2]. cbn [outside]. split; [exact H1|].
    split; [exact (outside_mem _ _ _ _ HinQ H2)| exact I]. }
  destruct (g_own_write c s m m' _ sp tp lo E MU' WM MI') as [E' FR'].
  do 18 eexists. split; [reflexivity|]. split; [exact FRM'|]. split; [exact E'|]. split; [exact FR'|].
  split.
  - apply (munch_keeps usegs _ _ m m' MU WM). intros x Hx.
    destruct (not_outside_in _ _ Hx) as (l & h & Hlh & Hx').
    destruct (fp_of_oblocks _ _ Hlh) as (b & Hb & Eb). injection Eb as -> ->.
    destruct (snp_owned_apart c s m O1 q n O2 sp tp lo b E Hb) as (B1 & B2).
    cbn [outside]. split; [lia| split; [lia| exact I]].
  - split; [rewrite Er; reflexivity|].
    unfold Prelim.zlength in HN. rewrite Z.min_r in DST by (unfold Prelim.zlength; lia).
    unfold Prelim.zlength in DST. rewrite Nat2Z.id in DST.
    rewrite firstn_all2 in DST by (unfold MgU.P.Printf_lib.zb; rewrite length_map; lia).
    replace (gz_bytes (out ++ [0])) with (MgU.P.Printf_lib.zb out ++ [Z_to_bv 8 0])
      by (unfold gz_bytes, MgU.P.Printf_lib.zb; rewrite map_app; reflexivity).
    eapply snp_u8arr_head; [exact DST|]. unfold MgU.P.Printf_lib.zb. rewrite length_map. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The two contracts                                                         *)
(* ------------------------------------------------------------------------- *)

Variable cstk : gz_callee -> Z.
Hypothesis CSTK_SNP : MgU.P.F_snprintf_sn.SNP_DEPTH <= cstk CSnprintf.

Lemma br_snprintf1 : UCallees.snprintf1_cspec cstk gaddr genv gframe.
Proof.
  intros O1 O2 q n Fm P1 bs1 HL HN Hn31 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 t3 t4 t5 t6 F fc m c s lo Henv (-> & -> & Hq0 & Hq1 & HFm & -> & HC & HH & HS & ->) Hlo Hsp Hfc.
  apply implM_ret. change (gzio_callee_pc_u CSnprintf) with (symaddr Symbols.Ubsan.s_snprintf).
  assert (Hn1 : 1 <= n) by (unfold zlen in HN; lia).
  pose proof Henv as (HP & _ & _ & SPB & B62 & ST & LOSP & LOC & LOG & _ & _ & MI & _).
  assert (Hin : In (q, n) (O1 ++ (q, n) :: O2)) by (apply in_or_app; right; left; reflexivity).
  destruct (g_owned_cells c s m _ sp tp lo q n Henv Hin) as (jd & DSTc).
  destruct (genv_block c s m _ sp tp lo (oblock (q, n)) Henv ltac:(apply in_or_app; left; apply in_map; exact Hin))
    as (Q0 & Q1 & Q2 & Q3).
  change (blk_addr (oblock (q, n))) with (gaddr q) in Q0, Q2, Q3. change (blk_size (oblock (q, n))) with n in Q1, Q2, Q3.
  destruct (snp_fmt m Fm fmt_s MI HFm ltac:(unfold zlen; cbn; lia)) as (FB & FA0 & FA1 & EFm).
  destruct (snp_str_arg c s m O1 q n O2 sp tp lo P1 bs1 Henv ltac:(lia) ltac:(lia) HC HH HS) as [ARG AOFF].
  pose proof (MgU.P.Drv_kit.RHEAP_ssp _ _ _ HP) as SSP.
  pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq.
  unfold MgU.P.Layout.GLOBALS_TOP in LOG.
  eapply evt_mono.
  { pose proof (MgU.P.F_snprintf_sn.snprintf_s_proof PrintfModel.FPP_none ra sp gp tp t0 t1 t2 s0 s1 (wz (gaddr q)) (wz n)
                  (wz Fm) (wz P1) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m (gaddr q) n
                  (Fm mod 2 ^ 64) jd bs1 lo rr_guard) as SNP.
    cbv zeta in SNP. apply SNP; clear SNP.
    - reflexivity.
    - reflexivity.
    - exact EFm.
    - exact DSTc.
    - lia.
    - unfold MgU.P.Layout.GLOBALS_TOP. lia.
    - lia.
    - change (MgU.P.Printf_lib.zb MgU.P.F_snprintf_sn.snp_fmt_s) with (gz_bytes (fmt_s ++ [0])). exact FB.
    - exact ARG.
    - exact AOFF.
    - unfold Prelim.zlength, MgU.P.F_printf_iface.SN_CAP. unfold zlen in HL. lia.
    - exact ST.
    - lia.
    - unfold MgU.P.Layout.GLOBALS_TOP. lia.
    - lia.
    - exact SSP.
    - exact MI.
    - exact Hfc.
    - lia.
    - unfold MgU.P.Layout.STATIC_SPLIT. change (zlen fmt_s) with 2 in FA1. lia. }
  intros ms' POST.
  exact (snp_gz_post c s m O1 q n O2 sp tp lo ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F jd bs1 (zlen bs1) ms'
           Henv HN eq_refl POST).
Qed.

Lemma br_snprintf3 : snprintf3_cspec cstk gaddr genv gframe.
Proof.
  intros O1 O2 q n Fm P1 P2 P3 bs1 bs2 bs3 HL HN Hn31 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Henv
    (-> & -> & Hq0 & Hq1 & HFm & -> & HC1 & HH1 & HS1 & -> & HC2 & HH2 & HS2 & -> & HC3 & HH3 & HS3 & ->) Hlo Hsp Hfc.
  apply implM_ret. change (gzio_callee_pc_u CSnprintf) with (symaddr Symbols.Ubsan.s_snprintf).
  pose proof Henv as (HP & _ & _ & SPB & B62 & ST & LOSP & LOC & LOG & _ & _ & MI & _).
  assert (Hin : In (q, n) (O1 ++ (q, n) :: O2)) by (apply in_or_app; right; left; reflexivity).
  destruct (g_owned_cells c s m _ sp tp lo q n Henv Hin) as (jd & DSTc).
  destruct (genv_block c s m _ sp tp lo (oblock (q, n)) Henv ltac:(apply in_or_app; left; apply in_map; exact Hin))
    as (Q0 & Q1 & Q2 & Q3).
  change (blk_addr (oblock (q, n))) with (gaddr q) in Q0, Q2, Q3. change (blk_size (oblock (q, n))) with n in Q1, Q2, Q3.
  destruct (snp_fmt m Fm fmt_sss MI HFm ltac:(unfold zlen; cbn; lia)) as (FB & FA0 & FA1 & EFm).
  assert (Hn1 : 1 <= n) by (unfold zlen in *; lia).
  assert (Hlo' : lo <= bv_unsigned sp - MgU.P.F_snprintf_sn.SNP_DEPTH) by lia.
  destruct (snp_str_arg c s m O1 q n O2 sp tp lo P1 bs1 Henv Hn1 Hlo' HC1 HH1 HS1) as [ARG1 AOFF1].
  destruct (snp_str_arg c s m O1 q n O2 sp tp lo P2 bs2 Henv Hn1 Hlo' HC2 HH2 HS2) as [ARG2 AOFF2].
  destruct (snp_str_arg c s m O1 q n O2 sp tp lo P3 bs3 Henv Hn1 Hlo' HC3 HH3 HS3) as [ARG3 AOFF3].
  pose proof (MgU.P.Drv_kit.RHEAP_ssp _ _ _ HP) as SSP.
  pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq.
  unfold MgU.P.Layout.GLOBALS_TOP in LOG.
  eapply evt_mono.
  { pose proof (MgU.P.F_snprintf_sn.snprintf_sss_proof PrintfModel.FPP_none ra sp gp tp t0 t1 t2 s0 s1 (wz (gaddr q))
                  (wz n) (wz Fm) (wz P1) (wz P2) (wz P3) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                  (gaddr q) n (Fm mod 2 ^ 64) jd bs1 bs2 bs3 lo rr_guard) as SNP.
    cbv zeta in SNP. apply SNP; clear SNP.
    - reflexivity.
    - reflexivity.
    - exact EFm.
    - exact DSTc.
    - lia.
    - unfold MgU.P.Layout.GLOBALS_TOP. lia.
    - lia.
    - change (MgU.P.Printf_lib.zb MgU.P.F_snprintf_sn.snp_fmt_sss) with (gz_bytes (fmt_sss ++ [0])). exact FB.
    - exact ARG1.
    - exact AOFF1.
    - exact ARG2.
    - exact AOFF2.
    - exact ARG3.
    - exact AOFF3.
    - unfold Prelim.zlength, MgU.P.F_printf_iface.SN_CAP. unfold zlen in HL. lia.
    - exact ST.
    - lia.
    - unfold MgU.P.Layout.GLOBALS_TOP. lia.
    - lia.
    - exact SSP.
    - exact MI.
    - exact Hfc.
    - lia.
    - unfold MgU.P.Layout.STATIC_SPLIT. change (zlen fmt_sss) with 6 in FA1. lia. }
  intros ms' POST.
  replace (bs1 ++ bs2 ++ bs3 ++ [0]) with ((bs1 ++ bs2 ++ bs3) ++ [0]) by (rewrite <- !app_assoc; reflexivity).
  refine (snp_gz_post c s m O1 q n O2 sp tp lo ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F jd (bs1 ++ bs2 ++ bs3)
            (zlen bs1 + zlen bs2 + zlen bs3) ms' Henv _ _ POST).
  - unfold Prelim.zlength, zlen in *. rewrite !length_app. lia.
  - unfold Prelim.zlength, zlen. rewrite !length_app. lia.
Qed.

End WithCeiling.
