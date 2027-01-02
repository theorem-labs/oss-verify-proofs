(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (                    , C-ZINST batch 1,          ;            's              ): retarget_r5 FIXED the 11-15 image
   range in amcR (the 11-15 image's low and high bounds as literals) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).
   Comment reworded        (no literal addresses in comments;                ), text otherwise as           Proof only: shz_sub's last
   bullet (    , as the ASan A_dkitF port         ). *)
(* BOTH-image text Both/DUA/Zi/A_uwbodyF.v (b5 (                ), seat of             ,           ), handed in in
                    NOT BUILT when handed in. How it was made, in the words of its draft header:
   b5 DRAFT, UNBUILT: the NON-WALK part of the both twin of                    under the split by name (made by                  ); the walk is in A_uwbodyFW.v *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        A_uwbodyF.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* pc-inflate (ASan (B),                      item 2): auwA_from_win, updatewindow's body from +0xf0 (the window set)
(* reloc_lits: moved to the unpatched link (         ) *)
(* reloc_lits: moved to the unpatched link (        ) *)
(* U6 stage: an earlier reloc pass's marker retired here (         ) *)
   to its return on the set-16 dsl ASan image, in the footprint form:        's DU/Zi/H_uwrunU (uw_from_win) replayed
   through FpKitA with the shadow checks, and __asan_memcpy through mmap-port's rw_cells companion
   (D6A/CalleeR6a.asan_memcpy_run6aR). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation mem := (word -> option byte).
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation asan_win := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win.
Local Notation win_shad_rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng.

(** ** Sub-ranges of the facts __asan_memcpy asks *)

Lemma shz_sub : forall m P len P' len', shz psegs m P len -> 0 <= P -> P <= P' -> 0 < len' -> P' + len' <= P + len ->
  shz psegs m P' len'.
Proof.
  intros m P len P' len' (r & RL & U) P0 L1 L2 L3.
  set (g0 := Z.shiftr P 3). set (gl := Z.shiftr (P + len - 1) 3).
  set (g0' := Z.shiftr P' 3). set (gl' := Z.shiftr (P' + len' - 1) 3).
  assert (EQ : g0 = P / 8 /\ gl = (P + len - 1) / 8 /\ g0' = P' / 8 /\ gl' = (P' + len' - 1) / 8).
  { subst g0 gl g0' gl'. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. repeat split. }
  destruct EQ as (E0 & El & E0' & El').
  assert (M1 : g0 <= g0') by (rewrite E0, E0'; apply Z.div_le_mono; lia).
  assert (M2 : gl' <= gl) by (rewrite El, El'; apply Z.div_le_mono; lia).
  assert (M3 : g0' <= gl') by (rewrite E0', El'; apply Z.div_le_mono; lia).
  assert (NL : Z.of_nat (nshz P len) = gl - g0 + 1) by (unfold nshz; fold g0 gl; rewrite Z2Nat.id; lia).
  assert (NL' : Z.of_nat (nshz P' len') = gl' - g0' + 1) by (unfold nshz; fold g0' gl'; rewrite Z2Nat.id; lia).
  exists (if gl' =? gl then r else 0). split.
  - destruct (Z.eqb_spec gl' gl) as [Eg|Eg]; [| left; reflexivity].
    destruct RL as [R0|(R1 & R2)]; [left; exact R0| right; split; [exact R1|]].
    rewrite El, El' in Eg. Z.div_mod_to_equations. lia.
  - unfold u8ro, shadow_of in *. destruct U as (UA & UL & UB).
    unfold shz_bytes in *. rewrite length_app, repeat_length in UL. cbn [length] in UL.
    split; [lia|]. split.
    { rewrite length_app, repeat_length. cbn [length]. lia. }
    intros i Hi. rewrite length_app, repeat_length in Hi. cbn [length] in Hi.
    replace (Z.shiftr P' 3 + SHB + Z.of_nat i) with (Z.shiftr P 3 + SHB + Z.of_nat (Z.to_nat (g0' - g0) + i)) by (fold g0 g0'; lia).
    rewrite (UB (Z.to_nat (g0' - g0) + i)%nat) by (rewrite length_app, repeat_length; cbn [length]; lia).
    assert (HN : (Nat.pred (nshz P len) = Z.to_nat (gl - g0))%nat) by lia.
    assert (HN' : (Nat.pred (nshz P' len') = Z.to_nat (gl' - g0'))%nat) by lia.
    rewrite HN, HN'.
    destruct (Nat.lt_ge_cases i (Z.to_nat (gl' - g0'))) as [Li|Li].
    + rewrite nth_error_app1 by (rewrite repeat_length; lia).
      rewrite nth_error_app1 by (rewrite repeat_length; lia).
      rewrite !nth_error_repeat by lia. reflexivity.
    + assert (Ei : i = Z.to_nat (gl' - g0')) by lia. subst i.
      rewrite (nth_error_app2 (repeat (Z_to_bv 8 0) (Z.to_nat (gl' - g0')))) by (rewrite repeat_length; lia).
      rewrite repeat_length, Nat.sub_diag. cbn [nth_error].
      destruct (Z.eqb_spec gl' gl) as [Eg|Eg].
      * rewrite nth_error_app2 by (rewrite repeat_length; lia). rewrite repeat_length.
        replace (Z.to_nat (g0' - g0) + Z.to_nat (gl' - g0') - Z.to_nat (gl - g0))%nat with 0%nat by lia. reflexivity.
      * (*                speed, proof only (the ASan A_dkitF port         's fix of the same copy): the strict bound once,
           then each side lia over three facts (2.18 s + 1.57 s u in one sentence before) *)
        assert (Lt : gl' < gl) by (clear - Eg M2; lia).
        rewrite nth_error_app1 by (rewrite repeat_length; clear - Lt M1 M3; lia).
        rewrite nth_error_repeat by (clear - Lt M1 M3; lia). reflexivity.
Qed.

Lemma asan_win_sub : forall m P n P' n', asan_win m P n -> P <= P' -> 0 <= n' -> P' + n' <= P + n -> asan_win m P' n'.
Proof.
  intros m P n P' n' (AR & NB & RLO & RHI & A1 & A2 & A3 & A4 & SW) L1 L2 L3.
  split; [unfold amem_rng in *; lia|]. split; [lia|]. exists RLO, RHI. split; [exact A1|]. split; [exact A2|]. split; [lia|]. split; [lia|]. exact SW.
Qed.

Lemma win_shad_rng_sub : forall RNG P n P' n', win_shad_rng RNG P n -> 0 <= P -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  win_shad_rng RNG P' n'.
Proof.
  intros RNG P n P' n' H P0 L1 L2 L3. unfold win_shad_rng in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in *.
  eapply rng_sub; [exact H| |]; rewrite !Z.shiftr_div_pow2 by (try lia; Z.div_mod_to_equations; lia); change (2 ^ 3) with 8.
  - assert (64 * (P / 64) <= 64 * (P' / 64)) by (apply Z.mul_le_mono_nonneg_l; [lia| apply Z.div_le_mono; lia]).
    assert (64 * (P / 64) / 8 <= 64 * (P' / 64) / 8) by (apply Z.div_le_mono; lia). lia.
  - assert (64 * ((P' + n' + 63) / 64) <= 64 * ((P + n + 63) / 64)) by (apply Z.mul_le_mono_nonneg_l; [lia| apply Z.div_le_mono; lia]).
    assert (64 * ((P' + n' + 63) / 64) / 8 <= 64 * ((P + n + 63) / 64) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.

(** ** __asan_memcpy at a call site, in the walk's memory terms *)

(** the call's agree_out as a munch over the destination, the stack window and its shadow *)
Lemma agree_munch3 : forall D n spc STK (m m' : mem),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out ((D, n) :: stk_out spc STK) m m' ->
  munch [(D, D + n); (spc - STK, spc); (shadow_of (spc - STK), shadow_of (spc - STK) + Z.of_nat (nshz (spc - STK) STK))] m m'.
Proof.
  intros D n spc STK m m' H x Hx. apply H. unfold stk_out. cbn [outside] in Hx.
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges]. lia.
Qed.

(**        's H_uwrunU.cb_split3 / cb_merge3 over psegs: a byte run cut in three, and glued back *)
Lemma cb_split3 : forall m A (bs : list byte) (o d : nat),
  rw_cells psegs m A [CB (length bs) bs] -> (o + d <= length bs)%nat ->
  rw_cells psegs m A [CB o (firstn o bs)] /\ rw_cells psegs m (A + Z.of_nat o) [CB d (firstn d (skipn o bs))]
  /\ rw_cells psegs m (A + Z.of_nat o + Z.of_nat d) [CB (length bs - o - d) (skipn (o + d) bs)].
Proof.
  intros m A bs o d H L.
  assert (H3 : rw_cells psegs m A ([CB o (firstn o bs)] ++ [CB d (firstn d (skipn o bs))] ++ [CB (length bs - o - d) (skipn (o + d) bs)])).
  { eapply rw_cells_reshape; [exact H| | |].
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r.
      assert (E : skipn (o + d) bs = skipn d (skipn o bs)) by (rewrite skipn_skipn; f_equal; lia).
      rewrite E, (firstn_skipn d (skipn o bs)), firstn_skipn. reflexivity.
    - cbn [cells_size csize app]. lia.
    - cbn [cells_wf cell_wf app]. rewrite length_firstn, length_firstn, length_skipn, length_skipn. repeat split; lia. }
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs _ _ _ _)) in H3. destruct H3 as [H1 H23].
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs _ _ _ _)) in H23. destruct H23 as [H2 H3].
  cbn [cells_size csize] in H2, H3. split; [exact H1|].
  replace (A + Z.of_nat (o + 0)) with (A + Z.of_nat o) in H2 by lia. split; [exact H2|].
  match type of H3 with rw_cells _ _ ?a _ => replace a with (A + Z.of_nat o + Z.of_nat d) in H3 by lia end. exact H3.
Qed.

Lemma cb_merge3 : forall m A (b1 b2 b3 : list byte),
  rw_cells psegs m A [CB (length b1) b1] -> rw_cells psegs m (A + Z.of_nat (length b1)) [CB (length b2) b2] ->
  rw_cells psegs m (A + Z.of_nat (length b1) + Z.of_nat (length b2)) [CB (length b3) b3] ->
  rw_cells psegs m A [CB (length (b1 ++ b2 ++ b3)) (b1 ++ b2 ++ b3)].
Proof.
  intros m A b1 b2 b3 H1 H2 H3.
  assert (H : rw_cells psegs m A ([CB (length b1) b1] ++ [CB (length b2) b2] ++ [CB (length b3) b3])).
  { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs _ _ _ _)). split; [exact H1|].
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs _ _ _ _)).
    cbn [cells_size csize]. rewrite !Nat.add_0_r. split; [exact H2|]. exact H3. }
  eapply rw_cells_reshape; [exact H| | |].
  - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
  - cbn [cells_size csize app]. rewrite !length_app. lia.
  - cbn [cells_wf cell_wf]. repeat split.
Qed.

(** shz across a run that leaves the range's shadow bytes alone *)
Lemma shz_munch : forall W (m m' : mem) P len, 0 <= P -> 0 < len -> shz psegs m P len -> munch W m m' ->
  disjoint_from W (shadow_of P) (Z.of_nat (nshz P len)) -> shz psegs m' P len.
Proof.
  intros W m m' P len P0 L0 (r & RL & U) MU D. exists r. split; [exact RL|]. unfold u8ro in *.
  eapply bytes_at_transport; [exact U| exact MU|]. unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
  assert (N1 : (1 <= nshz P len)%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    assert (P / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia). lia. }
  replace (Nat.pred (nshz P len) + 1)%nat with (nshz P len) by lia. exact D.
Qed.

(** H_uwrunU.rw_cells_CB0' over psegs *)
Lemma rw_cells_CB0'' : forall (m : mem) A, 0 <= A <= 2^64 -> rw_cells psegs m A [CB 0%nat []].
Proof.
  intros m A H. split; [split|].
  - cbn. split; [reflexivity| exact I].
  - unfold bytes_at. cbn. split; [lia|]. split; [lia|]. intros i Hi. lia.
  - unfold wr_at. cbn. split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.

(** H_uwrunU.lblit_length *)
Lemma lblit_length : forall bs o src, (o + length src <= length bs)%nat -> length (lblit bs o src) = length bs.
Proof. intros bs o src H. unfold lblit. rewrite !length_app, length_firstn, length_skipn. lia. Qed.

(** asan_win's shadow words are writability facts: any run that keeps writability keeps them *)
Lemma asan_win_wmono : forall (m m' : mem) P n, asan_win m P n -> wmono psegs m m' -> asan_win m' P n.
Proof.
  intros m m' P n (AR & NB & RLO & RHI & A1 & A2 & A3 & A4 & SW) WM. split; [exact AR|]. split; [exact NB|].
  exists RLO, RHI. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in *. change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *.
  exact (wr_at_transport psegs m m' _ _ SW WM).
Qed.

(** the shadow of a range of application memory: inside the shadow band, and apart from the stack window's shadow when
    the range is apart from the stack window (both ends of the window are 8-aligned) *)
Lemma sh_band : forall P len, 0 < len -> ((0 <= P /\ P + len <= 2147450880) \/ (17594333495296 <= P /\ P + len <= 2 ^ 47)) ->
  2147450880 <= shadow_of P /\ shadow_of P + Z.of_nat (nshz P len) <= 17594333495296.
Proof.
  intros P len L H. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.
Lemma sh_apart_stk : forall P len sp, 0 <= P -> 0 < len -> sp mod 16 = 0 -> 4208 <= sp ->
  (P + len <= sp - 112 - 4096 \/ sp - 112 <= P) ->
  shadow_of P + Z.of_nat (nshz P len) <= shadow_of (sp - 112 - 4096) \/ shadow_of (sp - 112 - 4096) + 512 <= shadow_of P.
Proof.
  intros P len sp P0 L H16 S0 H. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** __asan_memcpy's stack window below updatewindow's frame, [sp - 112 - 4096, sp - 112), and its 512 shadow bytes *)
Lemma shStk : forall sp, sp mod 16 = 0 -> 17594333495296 <= sp - 4208 -> sp <= 2 ^ 47 ->
  Z.of_nat (nshz (sp - 112 - 4096) 4096) = 512 /\ shadow_of (sp - 112) = shadow_of (sp - 112 - 4096) + 512
  /\ 2147450880 <= shadow_of (sp - 112 - 4096) /\ shadow_of (sp - 112 - 4096) + 512 <= 17594333495296.
Proof.
  intros sp H16 HL HH. unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** the state block's shadow and the stack window's shadow do not meet *)
Lemma shS_stk : forall S sp, S mod 8 = 0 -> sp mod 16 = 0 -> (S + 96 <= sp - 4208 \/ sp <= S) -> 0 <= S ->
  Z.shiftr (S + 68) 3 + 2147450880 + 4 <= shadow_of (sp - 112 - 4096)
  \/ shadow_of (sp - 112) <= Z.shiftr (S + 68) 3 + 2147450880.
Proof.
  intros S sp HS H16 HA S0. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

Section Body.
Context {rc : runConstT}.
Hypothesis MCR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeR6a.asan_memcpy_run6aR.

Lemma amcR : forall RNG (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra spw gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (spc D Sr n : Z) (src junk : list byte),
  spw = Z_to_bv 64 spc -> 0 <= spc < 2 ^ 64 ->
  0 <= D -> D + n < 2 ^ 64 -> 0 <= Sr -> Sr + n < 2 ^ 64 -> 0 <= n ->
  bytes_at psegs m Sr src -> length src = Z.to_nat n -> rw_cells psegs m D [CB (Z.to_nat n) junk] ->
  (D + n <= Sr \/ Sr + n <= D) ->
  (0 < n -> shz psegs m Sr n /\ shz psegs m D n /\ asan_win m Sr n /\ asan_win m D n) ->
  rt_cellsA m -> mem_inv psegs m ->
  HIGHMEM_LO <= spc - AM_STK -> spc <= 2 ^ 47 -> stk_shz0 psegs m spc AM_STK -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (spc - AM_STK) AM_STK ->
  (D + n <= spc - AM_STK \/ spc <= D) -> (Sr + n <= spc - AM_STK \/ spc <= Sr) ->
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (spc - AM_STK) AM_STK -> rng RNG Sr n -> rng RNG D n ->
  (0 < n -> win_shad_rng RNG Sr n /\ win_shad_rng RNG D n) ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
     rw_cells psegs m' D [CB (Z.to_nat n) src] ->
     munch [(D, D + n); (spc - AM_STK, spc); (shadow_of (spc - AM_STK), shadow_of (spc - AM_STK) + Z.of_nat (nshz (spc - AM_STK) AM_STK))] m m' ->
     wmono psegs m m' -> stk_shz0 psegs m' spc AM_STK -> mem_inv psegs m' ->
     evtF psegs RNG Q (MS (mkR ra spw gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR ra spw gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 Sr) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.A6A_ASAN_MEMCPY) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros ESP SPR D0 DH S0 SH N0 SRC LEN DST SEP SHZ RT MI SPL SPH SZ0 MAP SEPD SEPS RIMG RSTK RS RD RWIN K.
  assert (BSP : bv_unsigned spw = spc) by (subst spw; apply unsigned_lit; lia).
  assert (RDN : rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw Sr) (Z.to_nat n) = Some src).
  { change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
    pose proof (bytes_at_rdn psegs m Sr src 0 (length src) SRC ltac:(lia)) as R.
    rewrite Z.add_0_r, skipn_O, firstn_all in R. rewrite LEN in R. exact R. }
  eapply evtF_cut.
  { change (seg_rom psegs) with (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs).
    change psegs with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs at 1.
    eapply (MCR RNG ra spw gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 Sr) (Z_to_bv 64 n) a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m D Sr (Z.to_nat n) src junk);
      rewrite ?BSP, ?Z2Nat.id by lia;
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *;
      first [ exact RDN | exact DST | exact RT | exact MI | exact SZ0 | exact MAP | exact RIMG | exact RSTK | exact RS
            | exact RD | exact RWIN | exact SHZ | reflexivity | lia ]. }
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & DC & AG & SZ & GR & MI').
  subst ms'. rewrite BSP in AG, SZ. rewrite LEN, Z2Nat.id in AG by lia.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *.
  change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
  rewrite LEN in DC.
  eapply K; [exact DC | exact (agree_munch3 _ _ _ _ _ _ AG) | exact (wmono_grow psegs m m' GR) | exact SZ | exact MI'].
Qed.

(** shadow(P + off) = the atom base X + k, off in granule k of P + 56 (P + 56 8-aligned); E : id (X = shadow(P + 56)) *)
Lemma sh_off : forall P X off k, P mod 8 = 0 -> 0 <= P -> X = Z.shiftr (P + 56) 3 + 2147450880 -> 0 <= k ->
  56 + 8 * k <= off < 64 + 8 * k -> Z.shiftr (P + off) 3 + 2147450880 = X + k.
Proof.
  intros P X off k HP P0 EX K0 HO. subst X. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

(** the shadow of a block S + 56 .. S + 80 of application memory: apart from the block, inside the shadow band *)
Lemma shS_facts : forall S, S mod 8 = 0 -> 0 < S ->
  ((0 <= S /\ S + 96 <= 2147450880) \/ (17594333495296 <= S /\ S + 96 <= 2 ^ 47)) ->
  (Z.shiftr (S + 68) 3 + 2147450880 + 4 <= S + 68 \/ S + 96 <= Z.shiftr (S + 68) 3 + 2147450880)
  /\ 2147450880 <= Z.shiftr (S + 68) 3 + 2147450880 /\ Z.shiftr (S + 68) 3 + 2147450880 + 4 <= 17594333495296.
Proof.
  intros S HS S0 HM. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

(** zlib 1.4 (                 ): the same on the window block's base P + 68 (not 8-aligned; P is): granule k of it is
    [P + 64 + 8 k, P + 72 + 8 k) *)
Lemma sh_offS : forall P X off k, P mod 8 = 0 -> X = Z.shiftr (P + 68) 3 + 2147450880 ->
  64 + 8 * k <= off < 72 + 8 * k -> Z.shiftr (P + off) 3 + 2147450880 = X + k.
Proof.
  intros P X off k HP EX HO. subst X. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

Local Ltac sh_atg E X P off k :=
  replace (Z.shiftr (P + off) 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply sh_offS; [assumption | exact E' | lia]).

(** wrap a hypothesis in id, out of lia's sight (lia case-splits every disjunction it sees) *)
Local Ltac hide H := let T := type of H in change (id T) in H.
(** a disjoint_from side goal over literal-sized cells *)
Local Ltac disj := cbn [disjoint_from cells_size csize Nat.add length]; rewrite ?repeat_length; repeat split; try exact I; lia.

Definition A_UW_94 : Z := AddrAU.f_updatewindow + 0x184.

(** a stack fact over ground above the image survives any run that keeps writability (the bytes there are the
    memory's own: DAUImg.ref_mrd_overlay / ref_wview_overlay) *)
Lemma stk_wmonoA : forall (m m' : mem) lo hi, stk psegs m lo hi -> AddrAU.img_hi <= lo -> wmono psegs m m' -> stk psegs m' lo hi.
Proof.
  intros m m' lo hi (S0 & S1 & S2) HI WM. split; [exact S0|]. split; [exact S1|]. intros a Ha.
  destruct (S2 a Ha) as (W0 & _). pose proof (WM _ W0) as W1. split; [exact W1|].
  assert (A0 : bv_unsigned (wa a) = a) by (apply wa_unsigned; lia).
  rewrite ref_wview_overlay in W1 by lia. rewrite ref_mrd_overlay by lia.
  destruct (m' (wa a)) as [b|]; [exists b; reflexivity| contradiction].
Qed.

(** A_zallocA.stk_mapped: a stack fact's bytes above the image are the memory's own *)
Lemma stk_mappedA : forall (m : mem) lo hi a n,
  stk psegs m lo hi -> AddrAU.img_hi <= lo -> lo <= a -> a + n <= hi -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m a n.
Proof.
  intros m lo hi a n (S0 & S1 & S2) HI L1 L2 x Hx.
  destruct (S2 (bv_unsigned x) ltac:(lia)) as (_ & b & Hb).
  unfold wa in Hb. rewrite (Z_to_bv_bv_unsigned x) in Hb.
  rewrite ref_mrd_overlay in Hb by lia. rewrite Hb. discriminate.
Qed.

Definition A_UW_RA_MF : Z := AddrAU.f_updatewindow + 0x2b8.

Definition A_UW_RA_M1 : Z := AddrAU.f_updatewindow + 0x218.

Definition A_UW_RA_M2 : Z := AddrAU.f_updatewindow + 0x250.

End Body.
