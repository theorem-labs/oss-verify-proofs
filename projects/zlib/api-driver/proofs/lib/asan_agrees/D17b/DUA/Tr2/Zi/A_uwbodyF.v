(*                      (                   ;                   /       ;     , ICOPY's import chain): r2
   edition D17b/DUA/Tr2/Zi/A_uwbodyF of the 11-15         D17b/DUA/Zi/A_uwbodyF.v (        , replay-free), by the counted
   rule file                                                   r2's updatewindow is the 11-15 code up to relocation
   (                , the bytecompare table): the walks are the 11-15 ones. Changes: import paths to the r2 Tr2 vocabulary
   and the body's qualified D6A / AsanW / ShadowWrA names; amcR's image-range premise names its bounds,
   rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) (11-15 wrote its own image range as literals;          's AU form);
   SPI's stack floor names AddrA.img_hi.     , proof only: shz_sub's last bullet as          's AU edition has it, the
   epilogues' 14-step zstep runs as one sentence per step. Statements as 11-15 except amcR's image-range premise, which now states
   the r2 image's range.
   The 11-15 headers follow. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        A_uwbodyF.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* pc-inflate (ASan (B),                      item 2): auwA_from_win, updatewindow's body from +0xf0 (the window set)
(* reloc_lits: moved to the unpatched link (         ) *)
(* reloc_lits: moved to the unpatched link (        ) *)
(* U6 stage: an earlier reloc pass's marker retired here (         ) *)
   to its return on the set-16 dsl ASan image, in the footprint form:        's DU/Zi/H_uwrunU (uw_from_win) replayed
   through FpKitA with the shadow checks, and __asan_memcpy through mmap-port's rw_cells companion
   (D6A/CalleeR6a.asan_memcpy_run6aR). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16 ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_updwinStmt A_updwinF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation mem := (word -> option byte).
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation asan_win := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win.
Local Notation win_shad_rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng.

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
      * (* r2 (         ,     , proof only):          's fix of the same bullet (its AU edition         , after the ASan
           A_dkitF port 75afa3f3): the strict bound once, then each side lia over three facts *)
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
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in *.
  eapply rng_sub; [exact H| |]; rewrite !Z.shiftr_div_pow2 by (try lia; Z.div_mod_to_equations; lia); change (2 ^ 3) with 8.
  - assert (64 * (P / 64) <= 64 * (P' / 64)) by (apply Z.mul_le_mono_nonneg_l; [lia| apply Z.div_le_mono; lia]).
    assert (64 * (P / 64) / 8 <= 64 * (P' / 64) / 8) by (apply Z.div_le_mono; lia). lia.
  - assert (64 * ((P' + n' + 63) / 64) <= 64 * ((P + n + 63) / 64)) by (apply Z.mul_le_mono_nonneg_l; [lia| apply Z.div_le_mono; lia]).
    assert (64 * ((P' + n' + 63) / 64) / 8 <= 64 * ((P + n + 63) / 64) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.

(** ** __asan_memcpy at a call site, in the walk's memory terms *)

(** the call's agree_out as a munch over the destination, the stack window and its shadow *)
Lemma agree_munch3 : forall D n spc STK (m m' : mem),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.agree_out ((D, n) :: stk_out spc STK) m m' ->
  munch [(D, D + n); (spc - STK, spc); (shadow_of (spc - STK), shadow_of (spc - STK) + Z.of_nat (nshz (spc - STK) STK))] m m'.
Proof.
  intros D n spc STK m m' H x Hx. apply H. unfold stk_out. cbn [outside] in Hx.
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges]. lia.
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
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs _ _ _ _)) in H3. destruct H3 as [H1 H23].
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs _ _ _ _)) in H23. destruct H23 as [H2 H3].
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
  { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs _ _ _ _)). split; [exact H1|].
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs _ _ _ _)).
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
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowWrA.shw in *. change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in *.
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
Hypothesis MCR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeR6a.asan_memcpy_run6aR.

Lemma amcR : forall RNG (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra spw gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (spc D Sr n : Z) (src junk : list byte),
  spw = Z_to_bv 64 spc -> 0 <= spc < 2 ^ 64 ->
  0 <= D -> D + n < 2 ^ 64 -> 0 <= Sr -> Sr + n < 2 ^ 64 -> 0 <= n ->
  bytes_at psegs m Sr src -> length src = Z.to_nat n -> rw_cells psegs m D [CB (Z.to_nat n) junk] ->
  (D + n <= Sr \/ Sr + n <= D) ->
  (0 < n -> shz psegs m Sr n /\ shz psegs m D n /\ asan_win m Sr n /\ asan_win m D n) ->
  rt_cellsA m -> mem_inv psegs m ->
  HIGHMEM_LO <= spc - AM_STK -> spc <= 2 ^ 47 -> stk_shz0 psegs m spc AM_STK -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (spc - AM_STK) AM_STK ->
  (D + n <= spc - AM_STK \/ spc <= D) -> (Sr + n <= spc - AM_STK \/ spc <= Sr) ->
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (spc - AM_STK) AM_STK -> rng RNG Sr n -> rng RNG D n ->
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
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.A6A_ASAN_MEMCPY) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros ESP SPR D0 DH S0 SH N0 SRC LEN DST SEP SHZ RT MI SPL SPH SZ0 MAP SEPD SEPS RIMG RSTK RS RD RWIN K.
  assert (BSP : bv_unsigned spw = spc) by (subst spw; apply unsigned_lit; lia).
  assert (RDN : rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Expr.zw Sr) (Z.to_nat n) = Some src).
  { change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs.
    pose proof (bytes_at_rdn psegs m Sr src 0 (length src) SRC ltac:(lia)) as R.
    rewrite Z.add_0_r, skipn_O, firstn_all in R. rewrite LEN in R. exact R. }
  eapply evtF_cut.
  { change (seg_rom psegs) with (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs).
    change psegs with OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs at 1.
    eapply (MCR RNG ra spw gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 Sr) (Z_to_bv 64 n) a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m D Sr (Z.to_nat n) src junk);
      rewrite ?BSP, ?Z2Nat.id by lia;
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in *;
      first [ exact RDN | exact DST | exact RT | exact MI | exact SZ0 | exact MAP | exact RIMG | exact RSTK | exact RS
            | exact RD | exact RWIN | exact SHZ | reflexivity | lia ]. }
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & DC & AG & SZ & GR & MI').
  subst ms'. rewrite BSP in AG, SZ. rewrite LEN, Z2Nat.id in AG by lia.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in *.
  change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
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

Definition A_UW_94 : Z := AddrA.f_updatewindow + 0x168.   (** updatewindow + 0x168: wsize in hand; copy >= wsize ? FULL : PART *)

(** [uwA_win94]: +0xf0 to +0x168: wsize = 0 sets wsize = 1 << wbits, whave = wnext = 0 (three 4-byte stores);
    s0 = S + 60, s7 = shadow_of (S + 60) (U: uwU_win_norm and the wsize test) *)
Lemma uwA_win94 : forall RNG (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
    (e copy wbits wsize whave wnext W : Z)
    (y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y23 y25 y26 y27 y28 y29 y30 y31 : word),
  uwA_geo sp lo pv S -> uwA_fp RNG sp pv S ->
  mem_inv psegs m -> uw_blk m S wbits wsize whave wnext W -> shz0 psegs m (S + 68) 28 ->
  0 <= wbits <= 15 -> (wsize = 0 \/ wsize = 2 ^ wbits) -> 0 <= whave < 2 ^ 32 -> 0 <= wnext < 2 ^ 32 ->
  (forall (m' : mem) (a0 a1 a2 : word),
     munch [(S + 72, S + 88)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     uw_blk m' S wbits (2 ^ wbits) (if wsize =? 0 then 0 else whave)
                                           (if wsize =? 0 then 0 else wnext) W ->
     shz0 psegs m' (S + 68) 28 ->
     evtF psegs RNG Q
       (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 (S + 72)) (Z_to_bv 64 e) a0 a1 a2 y13 y14
                y15 y16 y17 (Z_to_bv 64 copy) (Z_to_bv 64 (S + 88)) y20 (Z_to_bv 64 SHB) (Z_to_bv 64 S)
                (Z_to_bv 64 (shadow_of (S + 72))) (Z_to_bv 64 (shadow_of (S + 88))) y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 A_UW_94) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 e) y10 y11 y12 y13 y14
             y15 y16 y17 (Z_to_bv 64 copy) (Z_to_bv 64 (S + 88)) y20 (Z_to_bv 64 SHB) (Z_to_bv 64 S) y23
             (Z_to_bv 64 (shadow_of (S + 88))) y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 A_UW_WIN) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m e copy wbits wsize whave wnext W
    y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y23 y25 y26 y27 y28 y29 y30 y31
    GEO FP MI WC SZS WBR WSZ WHR WNR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold A_UW_WIN, A_UW_94, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold amem_rng, HIGHMEM_LO, SHB in SM.
  unfold shz0 in SZS. rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]). unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  assert (SSA : Z.shiftr (S + 68) 3 + 2147450880 + 4 <= S + 68 \/ S + 96 <= Z.shiftr (S + 68) 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SS0 : 0 <= Z.shiftr (S + 68) 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  assert (P2 : 1 <= 2 ^ wbits <= 2 ^ 15) by (split; [pose proof (Z.pow_pos_nonneg 2 wbits ltac:(lia) ltac:(lia)); lia| apply Z.pow_le_mono_r; lia]).
  change (2 ^ 15) with 32768 in P2.
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
  pose proof (munch_refl [(S + 72, S + 88)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* add s0,s6,60 ; srl s7 ; add s7 ; lb shadow(S + 60) ; bnez ; lw a0 = wsize ; bnez a0 *)
  unfold SHB. zstep. zstep. zstep. sh_atg ESVS SVS S 72 1. A_u16.shz_rd SZS 1.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small wsize) by lia.
  assert (FOLD : forall m', u8ro psegs m' SVS (repeat (Z_to_bv 8 0) 4) -> shz0 psegs m' (S + 68) 28).
  { intros m' H. unfold shz0. rewrite (nshz_S68 S) by (first [exact S8 | lia]).
    unfold shadow_of, SHB. unfold id in ESVS. rewrite <- ESVS. exact H. }
  assert (E60 : SVS + 1 = shadow_of (S + 72))
    by (unfold shadow_of, SHB; unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia;
        change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  destruct WSZ as [WZ|WNZ].
  - subst wsize. zstep. if_false.
    (* add a0,s6,56 ; srl a1 ; add a1 ; lb shadow(S + 56) ; bnez *)
    zstep. zstep. zstep. sh_atg ESVS SVS S 68 0. A_u16.shz_rd SZS 0. zstep. zstep. if_false.
    (* lb a1,0(s7) ; lwu a0 = wbits ; bnez a1 *)
    zstep. zstep. rewrite (zx32_lit wbits) by lia. zstep. if_false.
    (* li a1,1 ; sllw a1 = 1 << wbits ; add a0,s6,68 ; sw a1 -> wsize *)
    zstep. zstep. try rewrite (unsigned_lit wbits) by lia. rewrite (shl1_swrap wbits) by lia. zstep. zstep.
    (* srl a1,a0,3 ; add a1 ; lb shadow(S + 68) ; bnez ; sw zero -> wnext *)
    zstep. zstep. sh_atg ESVS SVS S 80 2. A_u16.shz_rd SZS 2. zstep. zstep. if_false. zstep.
    (* add a0,s6,64 ; srl ; add ; lb shadow(S + 64) ; bnez ; sw zero -> whave *)
    zstep. zstep. zstep. sh_atg ESVS SVS S 76 1. A_u16.shz_rd SZS 1. zstep. zstep. if_false. zstep.
    rewrite E60.
    eapply K; [exact MU | exact WM | exact MI | exact (conj WC WCw) | exact (FOLD _ SZS)].
  - assert (WS0 : (wsize =? 0) = false) by (apply Z.eqb_neq; lia). rewrite WS0 in K.
    zstep. brF_t K1. clear K1.
    rewrite E60. rewrite WNZ in WC.
    eapply K; [exact MU | exact WM | exact MI | exact (conj WC WCw) | exact (FOLD _ SZS)].
Qed.

(** a stack fact over ground above the image survives any run that keeps writability (the bytes there are the
    memory's own: DAImg.ref_mrd_overlay / ref_wview_overlay) *)
Lemma stk_wmonoA : forall (m m' : mem) lo hi, stk psegs m lo hi -> AddrA.img_hi <= lo -> wmono psegs m m' -> stk psegs m' lo hi.
Proof.
  intros m m' lo hi (S0 & S1 & S2) HI WM. split; [exact S0|]. split; [exact S1|]. intros a Ha.
  destruct (S2 a Ha) as (W0 & _). pose proof (WM _ W0) as W1. split; [exact W1|].
  assert (A0 : bv_unsigned (wa a) = a) by (apply wa_unsigned; lia).
  rewrite ref_wview_overlay in W1 by lia. rewrite ref_mrd_overlay by lia.
  destruct (m' (wa a)) as [b|]; [exists b; reflexivity| contradiction].
Qed.

(** A_zallocA.stk_mapped: a stack fact's bytes above the image are the memory's own *)
Lemma stk_mappedA : forall (m : mem) lo hi a n,
  stk psegs m lo hi -> AddrA.img_hi <= lo -> lo <= a -> a + n <= hi -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m a n.
Proof.
  intros m lo hi a n (S0 & S1 & S2) HI L1 L2 x Hx.
  destruct (S2 (bv_unsigned x) ltac:(lia)) as (_ & b & Hb).
  unfold wa in Hb. rewrite (Z_to_bv_bv_unsigned x) in Hb.
  rewrite ref_mrd_overlay in Hb by lia. rewrite Hb. discriminate.
Qed.

Definition A_UW_RA_MF : Z := AddrA.f_updatewindow + 0x244.   (** updatewindow + 0x244: the ra of the full __asan_memcpy *)

(** [uwA_full94]: +0x168 with copy >= wsize (= 1 << wbits) to the return: the window = the last wsize copied bytes,
    whave = wsize, wnext = 0 (U: uw_full_run) *)
Lemma uwA_full94 : forall RNG (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
    (e copy wbits wh wn W : Z) (bs dcb junk : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (y1 y3 y4 y5 y6 y7 z10 z11 z12 y13 y14 y15 y16 y17 y20 y25 y26 y27 y28 y29 y30 y31 : word),
  uwA_geo sp lo pv S -> uwA_fp RNG sp pv S ->
  stk psegs m lo (sp - 112) -> mem_inv psegs m -> rt_cellsA m -> stk_shz0 psegs m (sp - 112) AM_STK ->
  uwA_frame sp m junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  uw_blk m S wbits (2 ^ wbits) wh wn W -> shz0 psegs m (S + 68) 28 ->
  rw_cells psegs m W [CB (Z.to_nat (2 ^ wbits)) bs] ->
  bytes_at psegs m (e - copy) dcb -> Z.of_nat (length dcb) = copy ->
  0 <= wbits <= 15 -> 0 <= wh < 2 ^ 32 -> 0 <= wn < 2 ^ 32 -> 2 ^ wbits <= copy < 2 ^ 31 -> copy <= e ->
  0 < W -> AddrA.img_hi <= W -> amem_rng W (2 ^ wbits) -> (W + 2 ^ wbits <= sp - 112 - AM_STK \/ sp <= W) ->
  (W + 2 ^ wbits <= S + 68 \/ S + 96 <= W) -> (W + 2 ^ wbits <= e - copy \/ e <= W) ->
  shz0 psegs m W (2 ^ wbits) -> asan_win m W (2 ^ wbits) -> rng RNG W (2 ^ wbits) -> win_shad_rng RNG W (2 ^ wbits) ->
  amem_rng (e - copy) copy -> (e <= sp - 112 - AM_STK \/ sp <= e - copy) -> (e <= S + 68 \/ S + 96 <= e - copy) ->
  shz psegs m (e - copy) copy -> asan_win m (e - copy) copy -> rng RNG (e - copy) copy ->
  win_shad_rng RNG (e - copy) copy ->
  (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
     munch [(sp - 112 - AM_STK, sp - 112); (shadow_of (sp - 112 - AM_STK), shadow_of (sp - 112)); (S + 68, S + 96);
            (W, W + 2 ^ wbits)] m m' -> wmono psegs m m' ->
     mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp -> stk_shz0 psegs m' (sp - 112) AM_STK ->
     uw_blk m' S wbits (2 ^ wbits) (2 ^ wbits) 0 W ->
     rw_cells psegs m' W [CB (Z.to_nat (2 ^ wbits)) (skipn (Z.to_nat (copy - 2 ^ wbits)) dcb)] ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 (S + 72)) (Z_to_bv 64 e) z10 z11 z12 y13 y14
             y15 y16 y17 (Z_to_bv 64 copy) (Z_to_bv 64 (S + 88)) y20 (Z_to_bv 64 SHB) (Z_to_bv 64 S)
             (Z_to_bv 64 (shadow_of (S + 72))) (Z_to_bv 64 (shadow_of (S + 88))) y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 A_UW_94) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m e copy wbits wh wn W bs dcb junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 z10 z11 z12 y13 y14 y15 y16 y17 y20 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI RT SZ0 FR WC SZS WB DB DL WBR WHR WNR CR EC W0 WI WM0 WST WS WE WSZ WAW RW RWW
    SM0 SST SSE SSZ SAW RSR RSW K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold A_UW_94, uwA_frame, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  unfold amem_rng, HIGHMEM_LO, SHB in SM, WM0, SM0. unfold HIGHMEM_LO in SPL.
  assert (P2 : 1 <= 2 ^ wbits <= 2 ^ 15) by (split; [pose proof (Z.pow_pos_nonneg 2 wbits ltac:(lia) ltac:(lia)); lia| apply Z.pow_le_mono_r; lia]).
  change (2 ^ 15) with 32768 in P2.
  set (ws := 2 ^ wbits) in *. clearbody ws.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (SPI : AddrA.img_hi + 4096 <= sp - 4208) by lia.   (* r2 (         ): 11-15 wrote its own image top as a literal here *)
  unfold shz0 in SZS. rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]). unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  destruct (shS_facts S S8 S0 ltac:(clear - SM S0; lia)) as (SSA & SSB1 & SSB2).
  (* the stack window's shadow *)
  destruct (shStk sp SP16 ltac:(lia) SPH) as (NSTK & ESTK & SKB1 & SKB2).
  pose proof (shS_stk S sp S8 SP16 ltac:(clear - SA LO; lia) ltac:(clear - S0; lia)) as SKS.
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
  set (SSTK := shadow_of (sp - 112 - 4096)) in *.
  assert (WTOP : W + ws <= 2 ^ 47) by (clear - WM0 P2; lia).
  assert (ETOP : e <= 2 ^ 47) by (clear - SM0 CR; lia).
  (* lia splits every disjunction in sight: hide them; each side goal unhides the ones it needs *)
  hide PVM. hide PVA. hide PS. hide SA. hide SM. hide WM0. hide WST. hide WS. hide WE. hide SM0. hide SST. hide SSE.
  hide SSA. hide SKS.
  pose proof (munch_refl [(S + 68, S + 96)] m) as MU. pose proof (wmono_refl psegs m) as WMO.
  (* lb shadow(S + 60) ; bnez ; lwu a2 = wsize ; sext.w a0,a2 ; bgeu s2,a0 -> +0x230 *)
  unfold shadow_of, SHB. sh_atg ESVS SVS S 72 1. A_u16.shz_rd SZS 1.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_lit ws) by lia. zstep. rewrite Z.add_0_r, (swrap32_small ws) by lia.
  zstep. brF_t K1. clear K1.
  (* +0x230: lbu shadow(S + 72) ; bnez ; ld a0 = window ; sub a1,s1,a2 ; jal __asan_memcpy *)
  sh_atg ESVS SVS S 88 3. A_u16.shz_rd SZS 3.
  zstep. zstep. if_false. zstep. zstep. zstep.
  (* __asan_memcpy(W, end - wsize, wsize): the last wsize copied bytes *)
  set (k := Z.to_nat (copy - ws)).
  assert (DB2 : bytes_at psegs m (e - ws) (skipn k dcb)).
  { pose proof DB as DB0. rewrite <- (firstn_skipn k dcb) in DB0. apply bytes_at_app in DB0. destruct DB0 as [_ DB0].
    rewrite length_firstn in DB0.
    replace (e - copy + Z.of_nat (Nat.min k (length dcb))) with (e - ws) in DB0 by (subst k; lia). exact DB0. }
  assert (LK : length (skipn k dcb) = Z.to_nat ws) by (rewrite length_skipn; subst k; lia).
  pose proof (proj2 (stk_split psegs m lo (sp - 112 - 4096) (sp - 112) ST ltac:(lia))) as STW.
  assert (MAPW : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (sp - 112 - 4096) 4096)
    by (eapply stk_mappedA; [exact STW| lia| lia| lia]).
  assert (SHZ1 : 0 < ws -> shz psegs m (e - ws) ws /\ shz psegs m W ws
                                  /\ asan_win m (e - ws) ws /\ asan_win m W ws).
  { intros _. split; [eapply shz_sub; [exact SSZ| lia| lia| lia| lia]|].
    split; [apply shz0_shz; [lia| lia| exact WSZ]|].
    split; [eapply asan_win_sub; [exact SAW| lia| lia| lia]| exact WAW]. }
  assert (RWS1 : 0 < ws -> win_shad_rng RNG (e - ws) ws /\ win_shad_rng RNG W ws).
  { intros _. split; [eapply win_shad_rng_sub; [exact RSW| lia| lia| lia| lia]| exact RWW]. }
  assert (RSTKW : rng RNG (sp - 112 - 4096) 4096) by (eapply rng_sub; [exact RSTK| lia| lia]).
  assert (RSR1 : rng RNG (e - ws) ws) by (eapply rng_sub; [exact RSR| lia| lia]).
  eapply (amcR RNG Q m F fc) with (spc := sp - 112) (D := W) (Sr := e - ws) (n := ws)
    (src := skipn k dcb) (junk := bs);
    [ reflexivity | lia | lia | lia | lia | lia | lia | exact DB2 | exact LK | exact WB | unfold id in WE; lia
    | exact SHZ1 | exact RT
    | exact MI | unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; lia | lia | exact SZ0 | exact MAPW
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; unfold id in WST; lia
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; unfold id in SST; lia
    | exact RIMG | exact RSTKW
    | exact RSR1 | exact RW | exact RWS1 | ].
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m1 DC1 MU1 WM1 SZ1 MI1.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in MU1, SZ1. rewrite NSTK in MU1. fold SSTK in MU1.
  rewrite ret_pc_even by lia.
  rewrite ESTK in SKS, K.
  (* carry the walk's facts across the call: it wrote W, the stack window and the window's shadow *)
  assert (WC1 : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits); C4 (Z_to_bv 64 ws); C4 (Z_to_bv 64 wh);
                                          C4 (Z_to_bv 64 wn)])
    by (eapply rw_cells_transport; [exact WC| exact MU1| exact WM1| unfold id in WS, SA, SM; disj]).
  assert (WC1w : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 W)])
    by (eapply rw_cells_transport; [exact WCw| exact MU1| exact WM1| unfold id in WS, SA, SM; disj]).
  lazymatch type of FR with rw_cells _ _ ?a ?cs =>
    assert (FR1 : rw_cells psegs m1 a cs)
      by (eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| unfold id in WST; disj]) end.
  assert (SZS1 : u8ro psegs m1 SVS (repeat (Z_to_bv 8 0) 4))
    by (unfold u8ro in *; eapply bytes_at_transport; [exact SZS| exact MU1| unfold id in WM0, SKS; disj]).
  assert (ST1 : stk psegs m1 lo (sp - 112)) by (eapply stk_wmonoA; [exact ST| lia| exact WM1]).
  assert (RT1 : rt_cellsA m1).
  { apply (rt_cellsA_eq_on m m1 RT). intros x Hx. apply MU1. cbn [outside]. lia. }
  clear WC FR SZS ST.
  (* the stores below write S + 64 / S + 68: the stepper needs S apart from the frame, its shadow and W *)
  unfold id in SA, SSA, WS, SM. hide MU1.   (* MU1 is the call's munch: no store of the walk lies in it *)
  pose proof (munch_refl [(S + 68, S + 96)] m1) as MU2. pose proof (wmono_refl psegs m1) as WM2.
  (* +0x244: add a0,s6,68 ; srl a1 ; add a1 ; lb shadow(S + 68) ; bnez ; sw zero -> wnext *)
  zstep. zstep. zstep. sh_atg ESVS SVS S 80 2. A_u16.shz_rd SZS1 2. zstep. zstep. if_false. zstep.
  (* lb shadow(S + 60) through s7 ; bnez ; add a1,s6,64 ; srl a0 ; add a0 ; lb shadow(S + 64) ; lw a2 = wsize ; bnez *)
  A_u16.shz_rd SZS1 1.
  zstep. zstep. if_false.
  zstep. zstep. zstep. sh_atg ESVS SVS S 76 1. A_u16.shz_rd SZS1 1. zstep. zstep. rewrite (sx32_small ws) by lia.
  zstep. if_false.
  (* li a0,0 ; sw a2 -> whave ; j ; the 13 restores ; add sp ; ret *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR1 ST1 sp. zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 112)] => replace (a + 112) with sp by lia end.
  unfold id in MU1.
  assert (SZ2 : stk_shz0 psegs m2 (sp - 112) 4096).
  { unfold stk_shz0, shz0, u8ro in *. fold SSTK in SZ1 |- *. eapply bytes_at_transport; [exact SZ1| exact MU2|].
    rewrite repeat_length, NSTK. cbn [disjoint_from]. split; [lia| exact I]. }
  assert (RT2 : rt_cellsA m2).
  { apply (rt_cellsA_eq_on m1 m2 RT1). intros x Hx. apply MU2. cbn [outside]. split; [lia| exact I]. }
  eapply K; [ | exact WM1 | exact MI1 | exact RT2 | exact ST1 | exact SZ2 | exact (conj WC1 WC1w) | exact DC1 ].
  eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
    unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia.
Qed.

Definition A_UW_RA_M1 : Z := AddrA.f_updatewindow + 0x1cc.   (** updatewindow + 0x1cc: the ra of the first partial __asan_memcpy *)

(** [uwA_done94]: +0x168 with copy <= wsize - wnext (copy < wsize): ONE __asan_memcpy into the window at wnext;
    wnext += copy (0 at wsize), whave += copy below wsize (U: uw_part_done) *)
Lemma uwA_done94 : forall RNG (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
    (e copy wbits wh wn W : Z) (bs dcb junk : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (y1 y3 y4 y5 y6 y7 z10 z11 z12 y13 y14 y15 y16 y17 y20 y25 y26 y27 y28 y29 y30 y31 : word),
  uwA_geo sp lo pv S -> uwA_fp RNG sp pv S ->
  stk psegs m lo (sp - 112) -> mem_inv psegs m -> rt_cellsA m -> stk_shz0 psegs m (sp - 112) AM_STK ->
  uwA_frame sp m junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  uw_blk m S wbits (2 ^ wbits) wh wn W -> shz0 psegs m (S + 68) 28 ->
  rw_cells psegs m W [CB (Z.to_nat (2 ^ wbits)) bs] ->
  bytes_at psegs m (e - copy) dcb -> Z.of_nat (length dcb) = copy ->
  0 <= wbits <= 15 -> 0 <= wh <= 2 ^ wbits -> 0 <= wn <= 2 ^ wbits -> 0 <= copy <= 2 ^ wbits - wn ->
  copy < 2 ^ wbits -> copy <= e -> e < 2 ^ 64 ->
  0 < W -> AddrA.img_hi <= W -> amem_rng W (2 ^ wbits) -> (W + 2 ^ wbits <= sp - 112 - AM_STK \/ sp <= W) ->
  (W + 2 ^ wbits <= S + 68 \/ S + 96 <= W) -> (copy = 0 \/ W + 2 ^ wbits <= e - copy \/ e <= W) ->
  shz0 psegs m W (2 ^ wbits) -> asan_win m W (2 ^ wbits) -> rng RNG W (2 ^ wbits) -> win_shad_rng RNG W (2 ^ wbits) ->
  (e <= sp - 112 - AM_STK \/ sp <= e - copy) -> rng RNG (e - copy) copy ->
  (0 < copy ->
     amem_rng (e - copy) copy /\ (e <= sp - 112 - AM_STK \/ sp <= e - copy) /\ (e <= S + 68 \/ S + 96 <= e - copy)
     /\ shz psegs m (e - copy) copy /\ asan_win m (e - copy) copy
     /\ rng RNG (e - copy) copy /\ win_shad_rng RNG (e - copy) copy) ->
  (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
     munch [(sp - 112 - AM_STK, sp - 112); (shadow_of (sp - 112 - AM_STK), shadow_of (sp - 112)); (S + 68, S + 96);
            (W, W + 2 ^ wbits)] m m' -> wmono psegs m m' ->
     mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp -> stk_shz0 psegs m' (sp - 112) AM_STK ->
     uw_blk m' S wbits (2 ^ wbits) (if wh <? 2 ^ wbits then wh + copy else wh)
                                           (if wn + copy =? 2 ^ wbits then 0 else wn + copy) W ->
     rw_cells psegs m' W [CB (Z.to_nat (2 ^ wbits)) (lblit bs (Z.to_nat wn) dcb)] ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 (S + 72)) (Z_to_bv 64 e) z10 z11 z12 y13 y14
             y15 y16 y17 (Z_to_bv 64 copy) (Z_to_bv 64 (S + 88)) y20 (Z_to_bv 64 SHB) (Z_to_bv 64 S)
             (Z_to_bv 64 (shadow_of (S + 72))) (Z_to_bv 64 (shadow_of (S + 88))) y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 A_UW_94) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m e copy wbits wh wn W bs dcb junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 z10 z11 z12 y13 y14 y15 y16 y17 y20 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI RT SZ0 FR WC SZS WB DB DL WBR WHR WNR CR CN EC ETOP W0 WI WM0 WST WS WE WSZ WAW RW RWW SST0 RSR1 SRC K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold A_UW_94, uwA_frame, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  unfold amem_rng, HIGHMEM_LO, SHB in SM, WM0, SRC. unfold HIGHMEM_LO in SPL.
  assert (P2 : 1 <= 2 ^ wbits <= 2 ^ 15) by (split; [pose proof (Z.pow_pos_nonneg 2 wbits ltac:(lia) ltac:(lia)); lia| apply Z.pow_le_mono_r; lia]).
  change (2 ^ 15) with 32768 in P2.
  set (ws := 2 ^ wbits) in *. clearbody ws.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (SPI : AddrA.img_hi + 4096 <= sp - 4208) by lia.   (* r2 (         ): 11-15 wrote its own image top as a literal here *)
  unfold shz0 in SZS. rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]). unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  destruct (shS_facts S S8 S0 ltac:(clear - SM S0; lia)) as (SSA & SSB1 & SSB2).
  destruct (shStk sp SP16 ltac:(lia) SPH) as (NSTK & ESTK & SKB1 & SKB2).
  pose proof (shS_stk S sp S8 SP16 ltac:(clear - SA LO; lia) ltac:(clear - S0; lia)) as SKS.
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
  set (SSTK := shadow_of (sp - 112 - 4096)) in *.
  assert (WTOP : W + ws <= 2 ^ 47) by (clear - WM0 P2; lia).
  assert (STOP : S + 96 <= 2 ^ 47) by (clear - SM; lia).
  hide PVM. hide PVA. hide PS. hide SA. hide SM. hide WM0. hide WST. hide WS. hide WE. hide SSA. hide SKS. hide SRC.
  pose proof (munch_refl [(S + 68, S + 96)] m) as MU. pose proof (wmono_refl psegs m) as WMO.
  (* lb shadow(S + 60) ; bnez ; lwu a2 = wsize ; sext.w a0,a2 ; bgeu s2,a0 (copy < wsize: on) *)
  unfold shadow_of, SHB. sh_atg ESVS SVS S 72 1. A_u16.shz_rd SZS 1.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_lit ws) by lia. zstep. rewrite Z.add_0_r, (swrap32_small ws) by lia.
  zstep. brF_f K1. clear K1.
  (* +0x17c: add s4,s6,68 ; srl s10 ; add s10 ; lb shadow(S + 68) ; bnez ; lwu a0 = wnext ; subw s11 ; mv s9 ; bltu *)
  zstep. zstep. zstep. sh_atg ESVS SVS S 80 2. A_u16.shz_rd SZS 2. zstep. zstep. if_false.
  zstep. rewrite (zx32_lit wn) by lia. zstep.
  rewrite (swrap32_small (ws - wn)) by lia. zstep. zstep. brF_f K2. clear K2. zstep.
  (* +0x1a4: lbu shadow(S + 72) ; bnez ; ld a1 = window ; sll ; add a0 = W + wnext ; sll ; srl ; sub a1 ; srl ; jal *)
  sh_atg ESVS SVS S 88 3. A_u16.shz_rd SZS 3. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (Z.mod_small copy 4294967296) by lia.
  (* __asan_memcpy(W + wnext, end - copy, copy) over the window's middle third *)
  assert (BL : length bs = Z.to_nat ws) by (destruct WB as [[[BW _] _] _]; exact BW).
  rewrite <- BL in WB.
  destruct (cb_split3 m W bs (Z.to_nat wn) (Z.to_nat copy) WB ltac:(lia)) as (WA & WMID & WCC).
  rewrite Z2Nat.id in WMID by lia. rewrite !Z2Nat.id in WCC by lia.
  pose proof (proj2 (stk_split psegs m lo (sp - 112 - 4096) (sp - 112) ST ltac:(lia))) as STW.
  assert (MAPW : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (sp - 112 - 4096) 4096)
    by (eapply stk_mappedA; [exact STW| lia| lia| lia]).
  assert (SHZ1 : 0 < copy -> shz psegs m (e - copy) copy /\ shz psegs m (W + wn) copy
                             /\ asan_win m (e - copy) copy /\ asan_win m (W + wn) copy).
  { intros C0. unfold id in SRC. destruct (SRC C0) as (_ & _ & _ & SSZ & SAW & _).
    split; [exact SSZ|]. split; [eapply (shz_sub m W ws); [apply shz0_shz; [lia| lia| exact WSZ]| lia| lia| lia| lia]|].
    split; [exact SAW| eapply asan_win_sub; [exact WAW| lia| lia| lia]]. }
  assert (RWS1 : 0 < copy -> win_shad_rng RNG (e - copy) copy /\ win_shad_rng RNG (W + wn) copy).
  { intros C0. unfold id in SRC. destruct (SRC C0) as (_ & _ & _ & _ & _ & _ & RSW).
    split; [exact RSW| eapply win_shad_rng_sub; [exact RWW| lia| lia| lia| lia]]. }
  assert (RDW : rng RNG (W + wn) copy) by (eapply rng_sub; [exact RW| lia| lia]).
  assert (RSTKW : rng RNG (sp - 112 - 4096) 4096) by (eapply rng_sub; [exact RSTK| lia| lia]).
  eapply (amcR RNG Q m F fc) with (spc := sp - 112) (D := W + wn) (Sr := e - copy) (n := copy)
    (src := dcb) (junk := firstn (Z.to_nat copy) (skipn (Z.to_nat wn) bs));
    [ reflexivity | lia | lia | lia | lia | lia | lia | exact DB | lia | exact WMID | unfold id in WE; lia
    | exact SHZ1 | exact RT
    | exact MI | unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; lia | lia | exact SZ0 | exact MAPW
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; unfold id in WST; lia
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; lia
    | exact RIMG | exact RSTKW | exact RSR1 | exact RDW | exact RWS1 | ].
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m1 DC1 MU1 WM1 SZ1 MI1.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in MU1, SZ1. rewrite NSTK in MU1. fold SSTK in MU1.
  rewrite ret_pc_even by lia.
  rewrite ESTK in SKS, K.
  (* carry the walk's facts across the call *)
  assert (WC1 : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits); C4 (Z_to_bv 64 ws); C4 (Z_to_bv 64 wh);
                                          C4 (Z_to_bv 64 wn)])
    by (eapply rw_cells_transport; [exact WC| exact MU1| exact WM1| unfold id in WS, SA, SM; disj]).
  assert (WC1w : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 W)])
    by (eapply rw_cells_transport; [exact WCw| exact MU1| exact WM1| unfold id in WS, SA, SM; disj]).
  lazymatch type of FR with rw_cells _ _ ?a ?cs =>
    assert (FR1 : rw_cells psegs m1 a cs)
      by (eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| unfold id in WST; disj]) end.
  assert (SZS1 : u8ro psegs m1 SVS (repeat (Z_to_bv 8 0) 4))
    by (unfold u8ro in *; eapply bytes_at_transport; [exact SZS| exact MU1| unfold id in WM0, SKS; disj]).
  assert (WA1 : rw_cells psegs m1 W [CB (Z.to_nat wn) (firstn (Z.to_nat wn) bs)])
    by (eapply rw_cells_transport; [exact WA| exact MU1| exact WM1| unfold id in WST, WM0; disj]).
  assert (WCC1 : rw_cells psegs m1 (W + wn + copy) [CB (length bs - Z.to_nat wn - Z.to_nat copy) (skipn (Z.to_nat wn + Z.to_nat copy) bs)])
    by (eapply rw_cells_transport; [exact WCC| exact MU1| exact WM1| unfold id in WST, WM0; disj]).
  assert (ST1 : stk psegs m1 lo (sp - 112)) by (eapply stk_wmonoA; [exact ST| lia| exact WM1]).
  assert (RT1 : rt_cellsA m1).
  { apply (rt_cellsA_eq_on m m1 RT). intros x Hx. apply MU1. cbn [outside]. lia. }
  (* the window after the copy: its three thirds glued back *)
  assert (WIN1 : rw_cells psegs m1 W [CB (Z.to_nat ws) (lblit bs (Z.to_nat wn) dcb)]).
  { assert (LA : length (firstn (Z.to_nat wn) bs) = Z.to_nat wn) by (rewrite length_firstn; lia).
    assert (LC : length (skipn (Z.to_nat wn + Z.to_nat copy) bs) = (length bs - Z.to_nat wn - Z.to_nat copy)%nat)
      by (rewrite length_skipn; lia).
    unfold lblit. replace (Z.to_nat wn + length dcb)%nat with (Z.to_nat wn + Z.to_nat copy)%nat by lia.
    replace (Z.to_nat ws) with (length (firstn (Z.to_nat wn) bs ++ dcb ++ skipn (Z.to_nat wn + Z.to_nat copy) bs))
      by (rewrite !length_app; lia).
    apply cb_merge3.
    - rewrite LA. exact WA1.
    - rewrite LA. replace (length dcb) with (Z.to_nat copy) by lia. rewrite Z2Nat.id by lia. exact DC1.
    - rewrite LA, LC. replace (W + Z.of_nat (Z.to_nat wn) + Z.of_nat (length dcb)) with (W + wn + copy) by lia.
      exact WCC1. }
  clear WC FR SZS ST WA WCC WMID WA1 WCC1 DC1.
  unfold id in SA, SSA, WS, SM. hide MU1.
  pose proof (munch_refl [(S + 68, S + 96)] m1) as MU2. pose proof (wmono_refl psegs m1) as WM2.
  (* +0x1cc: bgeu s11,s2 (wsize - wnext >= copy) -> +0x288 *)
  zstep. brF_t K3. clear K3.
  (* lb shadow(S + 68) ; bnez ; lb a1 = shadow(S + 60) ; lw a0 = wnext ; bnez a1 ; lw a1 = wsize ; addw ; xor ; seqz ;
     addi ; and *)
  A_u16.shz_rd SZS1 2. A_u16.shz_rd SZS1 1.
  zstep. zstep. if_false. zstep. zstep. rewrite (sx32_small wn) by lia. zstep. if_false.
  zstep. rewrite (sx32_small ws) by lia. zstep. zstep. zstep. zstep. zstep.
  rewrite (swrap32_small (wn + copy)) by lia. rewrite (Z.mod_small (wn + copy)) by lia.
  rewrite (andmask_eq (wn + copy) ws) by lia.
  (* add a0,s6,64 ; sw a2 -> wnext ; srl a2,a0,3 ; add s5 ; lb shadow(S + 64) ; bnez ; lw a2 = whave ; bgeu a2,a1 *)
  zstep. zstep. zstep. zstep. sh_atg ESVS SVS S 76 1. A_u16.shz_rd SZS1 1. zstep. zstep. if_false.
  zstep. rewrite (sx32_small wh) by lia. zstep.
  unfold id in MU1.
  destruct (Z_lt_ge_dec wh ws) as [WHL|WHG].
  - brF_f K4. clear K4.
    (* lb shadow(S + 64) through s5 ; bnez ; add a2,a2,s9 ; sw a2 -> whave *)
    A_u16.shz_rd SZS1 1. zstep. zstep. if_false. zstep. zstep.
    replace (wh <? ws) with true in K by (symmetry; apply Z.ltb_lt; lia).
    (* li a0,0 ; the 13 restores ; add sp ; ret *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR1 ST1 sp. zstep.
    apply evtF_done.
    match goal with |- context [Z_to_bv 64 (?a + 112)] => replace (a + 112) with sp by lia end.
    lazymatch goal with |- Q (MS _ _ _ _ _ ?mf _) =>
      assert (SZ2 : stk_shz0 psegs mf (sp - 112) 4096)
        by (unfold stk_shz0, shz0, u8ro in *; fold SSTK in SZ1 |- *; eapply bytes_at_transport; [exact SZ1| exact MU2|];
            rewrite repeat_length, NSTK; cbn [disjoint_from]; split; [lia| exact I]);
      assert (RT2 : rt_cellsA mf)
        by (apply (rt_cellsA_eq_on m1 mf RT1); intros x Hx; apply MU2; cbn [outside]; split; [lia| exact I]) end.
    eapply K; [ | exact WM1 | exact MI1 | exact RT2 | exact ST1 | exact SZ2 | exact (conj WC1 WC1w) | exact WIN1 ].
    eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
      unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx WNR CR; intuition lia.
  - brF_t K4. clear K4.
    replace (wh <? ws) with false in K by (symmetry; apply Z.ltb_ge; lia).
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR1 ST1 sp. zstep.
    apply evtF_done.
    match goal with |- context [Z_to_bv 64 (?a + 112)] => replace (a + 112) with sp by lia end.
    lazymatch goal with |- Q (MS _ _ _ _ _ ?mf _) =>
      assert (SZ2 : stk_shz0 psegs mf (sp - 112) 4096)
        by (unfold stk_shz0, shz0, u8ro in *; fold SSTK in SZ1 |- *; eapply bytes_at_transport; [exact SZ1| exact MU2|];
            rewrite repeat_length, NSTK; cbn [disjoint_from]; split; [lia| exact I]);
      assert (RT2 : rt_cellsA mf)
        by (apply (rt_cellsA_eq_on m1 mf RT1); intros x Hx; apply MU2; cbn [outside]; split; [lia| exact I]) end.
    eapply K; [ | exact WM1 | exact MI1 | exact RT2 | exact ST1 | exact SZ2 | exact (conj WC1 WC1w) | exact WIN1 ].
    eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
      unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx WNR CR; intuition lia.
Qed.

Definition A_UW_RA_M2 : Z := AddrA.f_updatewindow + 0x1f0.   (** updatewindow + 0x1f0: the ra of the second partial __asan_memcpy *)

(** [uwA_more94]: +0x168 with wsize - wnext < copy < wsize: the first d = wsize - wnext copied bytes at wnext, the
    remaining copy - d at 0; whave = wsize, wnext = copy - d (U: uw_part_more) *)
Lemma uwA_more94 : forall RNG (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
    (e copy wbits wh wn W : Z) (bs dcb junk : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (y1 y3 y4 y5 y6 y7 z10 z11 z12 y13 y14 y15 y16 y17 y20 y25 y26 y27 y28 y29 y30 y31 : word),
  uwA_geo sp lo pv S -> uwA_fp RNG sp pv S ->
  stk psegs m lo (sp - 112) -> mem_inv psegs m -> rt_cellsA m -> stk_shz0 psegs m (sp - 112) AM_STK ->
  uwA_frame sp m junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  uw_blk m S wbits (2 ^ wbits) wh wn W -> shz0 psegs m (S + 68) 28 ->
  rw_cells psegs m W [CB (Z.to_nat (2 ^ wbits)) bs] ->
  bytes_at psegs m (e - copy) dcb -> Z.of_nat (length dcb) = copy ->
  0 <= wbits <= 15 -> 0 <= wh <= 2 ^ wbits -> 0 <= wn <= 2 ^ wbits -> 2 ^ wbits - wn < copy < 2 ^ wbits -> copy <= e ->
  0 < W -> AddrA.img_hi <= W -> amem_rng W (2 ^ wbits) -> (W + 2 ^ wbits <= sp - 112 - AM_STK \/ sp <= W) ->
  (W + 2 ^ wbits <= S + 68 \/ S + 96 <= W) -> (W + 2 ^ wbits <= e - copy \/ e <= W) ->
  shz0 psegs m W (2 ^ wbits) -> asan_win m W (2 ^ wbits) -> rng RNG W (2 ^ wbits) -> win_shad_rng RNG W (2 ^ wbits) ->
  amem_rng (e - copy) copy -> (e <= sp - 112 - AM_STK \/ sp <= e - copy) -> (e <= S + 68 \/ S + 96 <= e - copy) ->
  shz psegs m (e - copy) copy -> asan_win m (e - copy) copy -> rng RNG (e - copy) copy ->
  win_shad_rng RNG (e - copy) copy ->
  (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
     munch [(sp - 112 - AM_STK, sp - 112); (shadow_of (sp - 112 - AM_STK), shadow_of (sp - 112)); (S + 68, S + 96);
            (W, W + 2 ^ wbits)] m m' -> wmono psegs m m' ->
     mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp -> stk_shz0 psegs m' (sp - 112) AM_STK ->
     uw_blk m' S wbits (2 ^ wbits) (2 ^ wbits) (copy - (2 ^ wbits - wn)) W ->
     rw_cells psegs m' W [CB (Z.to_nat (2 ^ wbits))
                            (lblit (lblit bs (Z.to_nat wn) (firstn (Z.to_nat (2 ^ wbits - wn)) dcb)) 0
                                   (skipn (Z.to_nat (2 ^ wbits - wn)) dcb))] ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 (S + 72)) (Z_to_bv 64 e) z10 z11 z12 y13 y14
             y15 y16 y17 (Z_to_bv 64 copy) (Z_to_bv 64 (S + 88)) y20 (Z_to_bv 64 SHB) (Z_to_bv 64 S)
             (Z_to_bv 64 (shadow_of (S + 72))) (Z_to_bv 64 (shadow_of (S + 88))) y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 A_UW_94) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m e copy wbits wh wn W bs dcb junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 z10 z11 z12 y13 y14 y15 y16 y17 y20 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI RT SZ0 FR WC SZS WB DB DL WBR WHR WNR CR EC W0 WI WM0 WST WS WE WSZ WAW RW RWW
    SM0 SST SSE SSZ SAW RSR RSW K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold A_UW_94, uwA_frame, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  unfold amem_rng, HIGHMEM_LO, SHB in SM, WM0, SM0. unfold HIGHMEM_LO in SPL.
  assert (P2 : 1 <= 2 ^ wbits <= 2 ^ 15) by (split; [pose proof (Z.pow_pos_nonneg 2 wbits ltac:(lia) ltac:(lia)); lia| apply Z.pow_le_mono_r; lia]).
  change (2 ^ 15) with 32768 in P2.
  set (ws := 2 ^ wbits) in *. clearbody ws.
  set (d := ws - wn) in *. assert (Ed : d = ws - wn) by reflexivity. clearbody d.
  set (c2 := copy - d). assert (Ec : c2 = copy - d) by reflexivity. clearbody c2.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (SPI : AddrA.img_hi + 4096 <= sp - 4208) by lia.   (* r2 (         ): 11-15 wrote its own image top as a literal here *)
  unfold shz0 in SZS. rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]). unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  destruct (shS_facts S S8 S0 ltac:(clear - SM S0; lia)) as (SSA & SSB1 & SSB2).
  destruct (shStk sp SP16 ltac:(lia) SPH) as (NSTK & ESTK & SKB1 & SKB2).
  pose proof (shS_stk S sp S8 SP16 ltac:(clear - SA LO; lia) ltac:(clear - S0; lia)) as SKS.
  (* the second copy's source and destination shadows, apart from the stack window's shadow *)
  pose proof (sh_apart_stk (e - c2) c2 sp ltac:(clear - SM0 Ec CR Ed WNR EC; lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - SST Ec CR Ed EC WNR; lia)) as SKR.
  pose proof (sh_apart_stk W c2 sp ltac:(lia) ltac:(lia) SP16 ltac:(lia) ltac:(clear - WST Ec CR Ed WNR; lia)) as SKW.
  pose proof (sh_band (e - c2) c2 ltac:(lia) ltac:(clear - SM0 Ec CR Ed WNR EC; lia)) as SBR.
  pose proof (sh_band W c2 ltac:(lia) ltac:(clear - WM0 Ec CR Ed WNR; lia)) as SBW.
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
  set (SSTK := shadow_of (sp - 112 - 4096)) in *.
  assert (WTOP : W + ws <= 2 ^ 47) by (clear - WM0 P2; lia).
  assert (ETOP : e <= 2 ^ 47) by (clear - SM0 CR Ed; lia).
  assert (STOP : S + 96 <= 2 ^ 47) by (clear - SM; lia).
  hide PVM. hide PVA. hide PS. hide SA. hide SM. hide WM0. hide WST. hide WS. hide WE. hide SM0. hide SST. hide SSE.
  hide SSA. hide SKS. hide SKR. hide SKW.
  pose proof (munch_refl [(S + 68, S + 96)] m) as MU. pose proof (wmono_refl psegs m) as WMO.
  (* lb shadow(S + 60) ; bnez ; lwu a2 = wsize ; sext.w a0,a2 ; bgeu s2,a0 (copy < wsize: on) *)
  unfold shadow_of, SHB. sh_atg ESVS SVS S 72 1. A_u16.shz_rd SZS 1.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_lit ws) by lia. zstep. rewrite Z.add_0_r, (swrap32_small ws) by lia.
  zstep. brF_f K1. clear K1.
  (* +0x17c: add s4,s6,68 ; srl s10 ; add s10 ; lb shadow(S + 68) ; bnez ; lwu a0 = wnext ; subw s11 = d ; mv s9 ; bltu *)
  zstep. zstep. zstep. sh_atg ESVS SVS S 80 2. A_u16.shz_rd SZS 2. zstep. zstep. if_false.
  zstep. rewrite (zx32_lit wn) by lia. zstep.
  rewrite (swrap32_small (ws - wn)) by lia. rewrite <- Ed. zstep. zstep. brF_t K2. clear K2.
  (* +0x1a4: lbu shadow(S + 72) ; bnez ; ld a1 = window ; sll ; add a0 = W + wnext ; sll ; srl ; sub a1 ; srl ; jal *)
  sh_atg ESVS SVS S 88 3. A_u16.shz_rd SZS 3. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (Z.mod_small copy 4294967296) by lia. rewrite (Z.mod_small d 4294967296) by lia.
  (* the first __asan_memcpy(W + wnext, end - copy, d): the window's tail gets the copy's first d bytes *)
  assert (BL : length bs = Z.to_nat ws) by (destruct WB as [[[BW _] _] _]; exact BW).
  rewrite <- BL in WB.
  destruct (cb_split3 m W bs (Z.to_nat wn) (Z.to_nat d) WB ltac:(lia)) as (WA & WMID & WCC).
  rewrite Z2Nat.id in WMID by lia. rewrite !Z2Nat.id in WCC by lia.
  pose proof DB as DB0. rewrite <- (firstn_skipn (Z.to_nat d) dcb) in DB0. apply bytes_at_app in DB0.
  destruct DB0 as [DB1 DB2]. rewrite length_firstn in DB2.
  replace (e - copy + Z.of_nat (Nat.min (Z.to_nat d) (length dcb))) with (e - c2) in DB2 by lia.
  pose proof (proj2 (stk_split psegs m lo (sp - 112 - 4096) (sp - 112) ST ltac:(lia))) as STW.
  assert (MAPW : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (sp - 112 - 4096) 4096)
    by (eapply stk_mappedA; [exact STW| lia| lia| lia]).
  assert (SHZ1 : 0 < d -> shz psegs m (e - copy) d /\ shz psegs m (W + wn) d
                          /\ asan_win m (e - copy) d /\ asan_win m (W + wn) d).
  { intros D0. split; [eapply (shz_sub m (e - copy) copy); [exact SSZ| lia| lia| lia| lia]|].
    split; [eapply (shz_sub m W ws); [apply shz0_shz; [lia| lia| exact WSZ]| lia| lia| lia| lia]|].
    split; [eapply asan_win_sub; [exact SAW| lia| lia| lia]| eapply asan_win_sub; [exact WAW| lia| lia| lia]]. }
  assert (RWS1 : 0 < d -> win_shad_rng RNG (e - copy) d /\ win_shad_rng RNG (W + wn) d).
  { intros D0. split; [eapply win_shad_rng_sub; [exact RSW| lia| lia| lia| lia]|].
    eapply win_shad_rng_sub; [exact RWW| lia| lia| lia| lia]. }
  assert (RSR1 : rng RNG (e - copy) d) by (eapply rng_sub; [exact RSR| lia| lia]).
  assert (RDW : rng RNG (W + wn) d) by (eapply rng_sub; [exact RW| lia| lia]).
  assert (RSTKW : rng RNG (sp - 112 - 4096) 4096) by (eapply rng_sub; [exact RSTK| lia| lia]).
  eapply (amcR RNG Q m F fc) with (spc := sp - 112) (D := W + wn) (Sr := e - copy) (n := d)
    (src := firstn (Z.to_nat d) dcb) (junk := firstn (Z.to_nat d) (skipn (Z.to_nat wn) bs));
    [ reflexivity | lia | lia | lia | lia | lia | lia | exact DB1 | rewrite length_firstn; lia | exact WMID
    | unfold id in WE; lia | exact SHZ1 | exact RT
    | exact MI | unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; lia | lia | exact SZ0 | exact MAPW
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; unfold id in WST; lia
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; unfold id in SST; lia
    | exact RIMG | exact RSTKW | exact RSR1 | exact RDW | exact RWS1 | ].
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m1 DC1 MU1 WM1 SZ1 MI1.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in MU1, SZ1. rewrite NSTK in MU1. fold SSTK in MU1.
  rewrite ret_pc_even by lia.
  rewrite ESTK in SKS, K.
  (* carry the walk's facts across the first call *)
  assert (WC1 : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits); C4 (Z_to_bv 64 ws); C4 (Z_to_bv 64 wh);
                                          C4 (Z_to_bv 64 wn)])
    by (eapply rw_cells_transport; [exact WC| exact MU1| exact WM1| unfold id in WS, SA, SM; disj]).
  assert (WC1w : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 W)])
    by (eapply rw_cells_transport; [exact WCw| exact MU1| exact WM1| unfold id in WS, SA, SM; disj]).
  lazymatch type of FR with rw_cells _ _ ?a ?cs =>
    assert (FR1 : rw_cells psegs m1 a cs)
      by (eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| unfold id in WST; disj]) end.
  assert (SZS1 : u8ro psegs m1 SVS (repeat (Z_to_bv 8 0) 4))
    by (unfold u8ro in *; eapply bytes_at_transport; [exact SZS| exact MU1| unfold id in WM0, SKS; disj]).
  assert (WA1 : rw_cells psegs m1 W [CB (Z.to_nat wn) (firstn (Z.to_nat wn) bs)])
    by (eapply rw_cells_transport; [exact WA| exact MU1| exact WM1| unfold id in WST, WM0; disj]).
  assert (WCC1 : rw_cells psegs m1 (W + wn + d) [CB (length bs - Z.to_nat wn - Z.to_nat d) (skipn (Z.to_nat wn + Z.to_nat d) bs)])
    by (eapply rw_cells_transport; [exact WCC| exact MU1| exact WM1| unfold id in WST, WM0; disj]).
  assert (DB21 : bytes_at psegs m1 (e - c2) (skipn (Z.to_nat d) dcb))
    by (eapply bytes_at_transport; [exact DB2| exact MU1| rewrite length_skipn; unfold id in WE, SST, SM0; disj]).
  assert (ST1 : stk psegs m1 lo (sp - 112)) by (eapply stk_wmonoA; [exact ST| lia| exact WM1]).
  assert (RT1 : rt_cellsA m1).
  { apply (rt_cellsA_eq_on m m1 RT). intros x Hx. apply MU1. cbn [outside]. lia. }
  (* the second call's shadow facts, carried across the first call *)
  assert (SHZR : shz psegs m1 (e - c2) c2).
  { eapply shz_munch; [lia| lia| eapply (shz_sub m (e - copy) copy); [exact SSZ| lia| lia| lia| lia]| exact MU1|].
    unfold id in SKR, WM0. cbn [disjoint_from]. lia. }
  assert (SHZW : shz psegs m1 W c2).
  { eapply shz_munch; [lia| lia| eapply (shz_sub m W ws); [apply shz0_shz; [lia| lia| exact WSZ]| lia| lia| lia| lia]
                       | exact MU1|].
    unfold id in SKW, WM0. cbn [disjoint_from]. lia. }
  assert (AWR : asan_win m1 (e - c2) c2) by (eapply asan_win_wmono; [eapply asan_win_sub; [exact SAW| lia| lia| lia]| exact WM1]).
  assert (AWW : asan_win m1 W c2) by (eapply asan_win_wmono; [eapply asan_win_sub; [exact WAW| lia| lia| lia]| exact WM1]).
  (* the window after the first copy *)
  set (src1 := firstn (Z.to_nat d) dcb) in *.
  set (bs1 := lblit bs (Z.to_nat wn) src1).
  assert (LS1 : length src1 = Z.to_nat d) by (subst src1; rewrite length_firstn; lia).
  assert (WIN1 : rw_cells psegs m1 W [CB (length bs1) bs1]).
  { assert (LA : length (firstn (Z.to_nat wn) bs) = Z.to_nat wn) by (rewrite length_firstn; lia).
    assert (LC : length (skipn (Z.to_nat wn + Z.to_nat d) bs) = (length bs - Z.to_nat wn - Z.to_nat d)%nat)
      by (rewrite length_skipn; lia).
    subst bs1. unfold lblit. rewrite LS1. apply cb_merge3.
    - rewrite LA. exact WA1.
    - rewrite LA, LS1. rewrite Z2Nat.id by lia. exact DC1.
    - rewrite LA, LS1, LC. replace (W + Z.of_nat (Z.to_nat wn) + Z.of_nat (Z.to_nat d)) with (W + wn + d) by lia.
      exact WCC1. }
  assert (LB1 : length bs1 = Z.to_nat ws) by (subst bs1; rewrite lblit_length; lia).
  clear WC FR SZS ST WA WCC WMID WA1 WCC1 DC1 DB DB1 DB2.
  hide MU1.
  (* +0x1cc: bgeu s11,s2 (d < copy: on) ; lbu shadow(S + 72) ; bnez ; subw s2 = copy - d ; ld a0 = window ; sll ; srl ;
     sub a1 ; jal *)
  zstep. brF_f K3. clear K3.
  A_u16.shz_rd SZS1 3. zstep. zstep. if_false.
  zstep. rewrite (swrap32_small (copy - d)) by lia. rewrite <- Ec.
  zstep. zstep. zstep. zstep. zstep.
  rewrite (Z.mod_small c2 4294967296) by lia.
  (* the second __asan_memcpy(W, end - c2, c2): the window's head gets the rest of the copy *)
  destruct (cb_split3 m1 W bs1 0 (Z.to_nat c2) WIN1 ltac:(lia)) as (WA2 & WMID2 & WCC2).
  cbn [skipn firstn Nat.add] in WMID2, WCC2. rewrite Z.add_0_r in WMID2, WCC2. rewrite Z2Nat.id in WCC2 by lia.
  pose proof (proj2 (stk_split psegs m1 lo (sp - 112 - 4096) (sp - 112) ST1 ltac:(lia))) as STW1.
  assert (MAPW1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m1 (sp - 112 - 4096) 4096)
    by (eapply stk_mappedA; [exact STW1| lia| lia| lia]).
  assert (SHZ2 : 0 < c2 -> shz psegs m1 (e - c2) c2 /\ shz psegs m1 W c2 /\ asan_win m1 (e - c2) c2 /\ asan_win m1 W c2)
    by (intros _; split; [exact SHZR| split; [exact SHZW| split; [exact AWR| exact AWW]]]).
  assert (RWS2 : 0 < c2 -> win_shad_rng RNG (e - c2) c2 /\ win_shad_rng RNG W c2).
  { intros _. split; [eapply win_shad_rng_sub; [exact RSW| lia| lia| lia| lia]|].
    eapply win_shad_rng_sub; [exact RWW| lia| lia| lia| lia]. }
  assert (RSR2 : rng RNG (e - c2) c2) by (eapply rng_sub; [exact RSR| lia| lia]).
  assert (RDW2 : rng RNG W c2) by (eapply rng_sub; [exact RW| lia| lia]).
  eapply (amcR RNG Q m1 F fc) with (spc := sp - 112) (D := W) (Sr := e - c2) (n := c2)
    (src := skipn (Z.to_nat d) dcb) (junk := firstn (Z.to_nat c2) bs1);
    [ reflexivity | lia | lia | lia | lia | lia | lia | exact DB21 | rewrite length_skipn; lia | exact WMID2
    | unfold id in WE; lia | exact SHZ2 | exact RT1
    | exact MI1 | unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; lia | lia | exact SZ1 | exact MAPW1
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; unfold id in WST; lia
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; unfold id in SST; lia
    | exact RIMG | exact RSTKW | exact RSR2 | exact RDW2 | exact RWS2 | ].
  intros t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' m2 DC2 MU2 WM2 SZ2 MI2.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in MU2, SZ2. rewrite NSTK in MU2. fold SSTK in MU2.
  rewrite ret_pc_even by lia.
  (* carry the facts across the second call *)
  assert (WC2 : rw_cells psegs m2 (S + 68) [C4 (Z_to_bv 64 wbits); C4 (Z_to_bv 64 ws); C4 (Z_to_bv 64 wh);
                                          C4 (Z_to_bv 64 wn)])
    by (eapply rw_cells_transport; [exact WC1| exact MU2| exact WM2| unfold id in WS, SA, SM; disj]).
  assert (WC2w : rw_cells psegs m2 (S + 88) [C8 (Z_to_bv 64 W)])
    by (eapply rw_cells_transport; [exact WC1w| exact MU2| exact WM2| unfold id in WS, SA, SM; disj]).
  lazymatch type of FR1 with rw_cells _ _ ?a ?cs =>
    assert (FR2 : rw_cells psegs m2 a cs)
      by (eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| unfold id in WST; disj]) end.
  assert (SZS2 : u8ro psegs m2 SVS (repeat (Z_to_bv 8 0) 4))
    by (unfold u8ro in *; eapply bytes_at_transport; [exact SZS1| exact MU2| unfold id in WM0, SKS; disj]).
  assert (WCC2' : rw_cells psegs m2 (W + c2) [CB (length bs1 - 0 - Z.to_nat c2) (skipn (Z.to_nat c2) bs1)])
    by (eapply rw_cells_transport; [exact WCC2| exact MU2| exact WM2| unfold id in WST, WM0; disj]).
  assert (ST2 : stk psegs m2 lo (sp - 112)) by (eapply stk_wmonoA; [exact ST1| lia| exact WM2]).
  assert (RT2 : rt_cellsA m2).
  { apply (rt_cellsA_eq_on m1 m2 RT1). intros x Hx. apply MU2. cbn [outside]. lia. }
  assert (WIN2 : rw_cells psegs m2 W [CB (Z.to_nat ws) (lblit bs1 0 (skipn (Z.to_nat d) dcb))]).
  { assert (LS2 : length (skipn (Z.to_nat d) dcb) = Z.to_nat c2) by (rewrite length_skipn; lia).
    unfold lblit at 1. cbn [firstn app Nat.add]. rewrite LS2.
    replace (Z.to_nat ws) with (length ([] ++ skipn (Z.to_nat d) dcb ++ skipn (Z.to_nat c2) bs1))
      by (rewrite !length_app, !length_skipn; cbn [length]; lia).
    apply cb_merge3.
    - cbn [length]. apply (rw_cells_CB0'' m2 W). lia.
    - cbn [length]. rewrite LS2. change (Z.of_nat 0) with 0. rewrite Z.add_0_r. exact DC2.
    - cbn [length firstn]. rewrite LS2, length_skipn.
      replace (W + Z.of_nat (length (firstn 0 bs1)) + Z.of_nat (Z.to_nat c2)) with (W + c2) by (rewrite firstn_O; cbn [length]; lia).
      replace (length bs1 - Z.to_nat c2)%nat with (length bs1 - 0 - Z.to_nat c2)%nat by lia. exact WCC2'. }
  clear WC1 FR1 SZS1 ST1 WCC2 WCC2' WA2 WMID2 DC2 WIN1 DB21.
  unfold id in SA, SSA, WS, SM. hide MU2.
  pose proof (munch_refl [(S + 68, S + 96)] m2) as MU3. pose proof (wmono_refl psegs m2) as WM3.
  (* +0x1f0: lb shadow(S + 68) ; bnez ; sw s2 -> wnext ; lb shadow(S + 60) ; bnez ; add a1,s6,64 ; srl ; add ;
     lb shadow(S + 64) ; lw a2 = wsize ; beqz -> li a0,0 ; sw a2 -> whave ; j ; the epilogue *)
  A_u16.shz_rd SZS2 2. zstep. zstep. if_false. zstep.
  A_u16.shz_rd SZS2 1.
  zstep. zstep. if_false.
  zstep. zstep. zstep. sh_atg ESVS SVS S 76 1. A_u16.shz_rd SZS2 1. zstep. zstep. rewrite (sx32_small ws) by lia.
  zstep. if_true.
  zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR2 ST2 sp. zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 112)] => replace (a + 112) with sp by lia end.
  unfold id in MU1, MU2.
  lazymatch goal with |- Q (MS _ _ _ _ _ ?mf _) =>
    assert (SZ3 : stk_shz0 psegs mf (sp - 112) 4096)
      by (unfold stk_shz0, shz0, u8ro in *; fold SSTK in SZ2 |- *; eapply bytes_at_transport; [exact SZ2| exact MU3|];
          rewrite repeat_length, NSTK; cbn [disjoint_from]; split; [lia| exact I]);
    assert (RT3 : rt_cellsA mf)
      by (apply (rt_cellsA_eq_on m2 mf RT2); intros x Hx; apply MU3; cbn [outside]; split; [lia| exact I]) end.
  rewrite <- Ec in K.
  eapply K; [ | eapply wmono_trans; [exact WM1| exact WM2] | exact MI2 | exact RT3 | exact ST2 | exact SZ3 | exact (conj WC2 WC2w)
            | exact WIN2 ].
  eapply munch_trans; [eapply munch_weaken; [| exact MU1]|];
    [unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx WNR Ed; intuition lia|].
  eapply munch_trans; [eapply munch_weaken; [| exact MU2]| eapply munch_weaken; [| exact MU3]];
    unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx WNR Ed Ec CR; intuition lia.
Qed.

End Body.
