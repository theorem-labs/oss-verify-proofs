(* SPDX-License-Identifier: MIT *)
(* gz_open's and gz_error's snprintf calls on gzio's ASan image, keeping the text.

   snprintf (the trampoline 0x470e8) is the sanitizer's interceptor: it spills its varargs at usp - 40, runs
   printf_common, calls REAL vsnprintf (musl, 0xbcaa8) on them (whose vfprintf call is again intercepted, IVsn's
   ivfsn_snc), checks the destination's written range and returns.  isnprintf_c puts ISnWalk.isnp_walkA_g, REAL
   vsnprintf (F_vsnprintf.vsnprintf_proof) and I_snpw.isnp_walkC together, for any static format whose two
   printf_common walks are silent. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Lib Require Import SysStep ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import FX_lib F_memset F_memcpy F_fwritex F_pop_arg F_printf_iface F_printf_core.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import F_printf_snsink F_sn_write F_towrite F_vfprintf F_vsnprintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import F_pkit R_m2s I_consts I_qck F_achk F_fpA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import I_pck I_pcbits I_pchead I_pcfmt I_vprintfw I_vfsnw I_vsnw2 I_snpw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzC3A Require Import IWalk IVsn ISnWalk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Spec Require Import PrintfModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* the spilled varargs as vsnprintf's va area *)
Lemma isnp_va' : forall (m : mem) usp c0 VA s2 s1 s0 ra c6 a3 a4 a5 a6 a7,
  rw_cells asegs m (usp + -96) [CB 8 c0; C8 VA; C8 s2; C8 s1; C8 s0; C8 ra; CB 8 c6; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] ->
  va_area m (usp + -40) [a3; a4; a5; a6; a7].
Proof.
  intros until a7. intros H.
  change [CB 8 c0; C8 VA; C8 s2; C8 s1; C8 s0; C8 ra; CB 8 c6; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7]
    with ([CB 8 c0; C8 VA; C8 s2; C8 s1; C8 s0; C8 ra; CB 8 c6] ++ [C8 a3; C8 a4; C8 a5; C8 a6; C8 a7]) in H.
  apply (proj1 (rw_cells_app asegs _ _ _ _)) in H. destruct H as [_ H]. cbn [cells_size csize Nat.add] in H.
  replace (usp + -96 + Z.of_nat 56) with (usp + -40) in H by lia.
  destruct H as [[_ B] _]. unfold va_area. cbn [u64s cells_bytes cbytes] in *. rewrite !app_nil_r in B. rewrite ?app_nil_r. exact B.
Qed.

Definition ISN_DEPTH : Z := 8160.   (* the interceptor's 2256-byte frames and REAL vsnprintf's VSN_DEPTH *)

(** printf_common's silence in the vfprintf interceptor inside REAL vsnprintf, with the spilled varargs in place *)
Definition vf_silent_sn (lo A usp D : Z) (dn : nat) (a3 a4 a5 a6 a7 : word) (m : mem) : Prop :=
  forall usp' (m' : mem), munch [(lo, usp); (D, D + Z.of_nat dn)] m m' -> wmono asegs m m' ->
    ro_cells asegs m' (usp + -40) [C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] ->
    lo <= usp' - IVFW_DEPTH -> usp' <= 2^47 -> usp' mod 16 = 0 -> usp' <= usp + -40 ->
    pcom_ok lo A (usp + -40) (usp' + -48) [(usp' - IVFW_DEPTH, usp')] m'.

Definition isn_c_post := ivsn_c_post.

Definition isnprintf_c_stmt : Prop :=
  forall (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (usp D n A : Z) (dn : nat) (junkd : list byte) (fmt : list Z) (args : list parg)
         (lo : Z) (canary : word) (r : Z) (o : list Z) (F0 B0 BS0 ap0 : Z),
    rw_cells asegs m D [CB dn junkd] ->
    bytes_at asegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
    (forall m', munch [(lo, usp); (D, D + Z.of_nat dn)] m m' -> args_ok F0 B0 BS0 m' lo usp ap0 [a3; a4; a5; a6; a7] args) ->
    printf_model OUT_sn OUTFP_sn fmt args [] = ITree.Ret (Ok (r, o)) -> r = zlength o ->
    vsn_fp_ok fmt args ->
    (length o < dn)%nat -> (zlength o <= n - 1) -> (1 <= n < 2^31) ->
    stk asegs m lo usp -> (lo <= usp - ISN_DEPTH) -> (GLOBALS_TOP <= lo) -> (usp <= 2^47) -> (usp mod 16 = 0) ->
    ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
    (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
    (D + Z.of_nat dn <= lo \/ usp <= D) -> (D + Z.of_nat dn <= 65536 \/ GLOBALS_TOP <= D) -> (D + Z.of_nat dn < 2^47) ->
    (kHighShadowEnd + 8 <= lo) -> ictx m -> (forall p n, lo <= p -> p + n <= usp -> chkr m p n) ->
    chkr m A (zlength fmt) -> rod_chk m -> chkr m D n -> (D + Z.of_nat dn <= SHADOW_LO \/ SHADOW_HI <= D) ->
    rod_chk_fp m -> frx_cell m -> pfcells m -> vsncells m ->
    pcom_ok_sn lo A usp a3 a4 a5 a6 a7 m -> vf_silent_sn lo A usp D dn a3 a4 a5 a6 a7 m ->
    evt asegs (isn_c_post ra usp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D dn junkd r o lo canary m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) (Z_to_bv 64 A) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x471c4) fc None m (seg_rom asegs)).

Section WithRIP.
Hypothesis RIP : rip_stmt.

Theorem isnprintf_c : isnprintf_c_stmt.
Proof using RIP.
  unfold isnprintf_c_stmt. intros until ap0.
  intros DST BY HF P1 AOK MODEL HR FPF ROOM Hn Hn1 ST LO GLO SPH S16 SSP MI FRM HA0 HA DD1 GD DHI
    HSH IC STKC FMTC ROD CHD DSH RODF FRX PFC VSN PCS VFS.
  unfold ISN_DEPTH, GLOBALS_TOP, STATIC_SPLIT, kHighShadowEnd, SHADOW_LO, SHADOW_HI in *.
  pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
  pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (zb_length fmt) as LZB. rewrite LZB in AB.
  unfold zlength in *.
  destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
  (* the interceptor's frames and printf_common, up to REAL vsnprintf *)
  eapply evt_cut.
  { eapply (isnp_walkA_g RIP usp D n A lo);
      first [exact ST | exact PFC | exact VSN | exact MI | exact S16 | exact PCS | lia | (unfold kHighShadowEnd; lia)]. }
  cbv beta. intros ms1 P. unfold isnpA_post in P.
  destruct P as (m1 & u0 & u1 & u2 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & j0 & j48 & j8 & junk & -> & MU1 & WM1 & MI1 & ST1 & FRs & FRt & FRb).
  assert (EU2256 : bv_unsigned (Z_to_bv 64 (usp + -2256)) = usp + -2256) by (apply unsigned_lit; lia).
  pose proof (rw_cells_transport asegs _ _ _ _ _ DST MU1 WM1 ltac:(cbn [disjoint_from cells_size csize]; rewrite ?Nat.add_0_r; lia)) as DST1.
  assert (BY1 : bytes_at asegs m1 A (zb fmt))
    by (eapply bytes_at_transport; [exact BY | exact MU1 | cbn [disjoint_from]; rewrite LZB; lia]).
  pose proof (ro_cells_transport asegs _ _ _ _ _ SSP1 MU1 ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as SSP1'.
  pose proof (ro_cells_transport asegs _ _ _ _ _ SSP2 MU1 ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as SSP2'.
  pose proof (isnp_va' _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRs) as VAA1. unfold va_area in VAA1.
  pose proof (isnp_slots _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRs) as SLOTS1.
  assert (MUX : forall m', munch [(lo, usp + -2256); (D, D + Z.of_nat dn)] m1 m' -> munch [(lo, usp); (D, D + Z.of_nat dn)] m m').
  { intros m' MU'. apply (munch_trans _ m m1 m').
    - eapply munch_weaken; [| exact MU1]. unfold sub_fp; intros ?x ?Hx; cbn [outside] in *; lia.
    - eapply munch_weaken; [| exact MU']. unfold sub_fp; intros ?x ?Hx; cbn [outside] in *; lia. }
  (* REAL vsnprintf at usp - 2256 on the spilled varargs, its vfprintf call by ivfsn_snc *)
  pose proof (vsnprintf_proof RIP PCSNC (ivfsn_snc RIP)) as VS. unfold vsnprintf_stmt in VS. cbv zeta in VS.
  eapply evt_cut.
  { eapply VS with (F := F) (fc := fc) (m := m1) (D := D) (n := n) (A := A) (VA := usp + -40) (dn := dn) (junkd := junkd)
               (fmt := fmt) (slots := [a3; a4; a5; a6; a7]) (args := args) (lo := lo) (canary := canary) (r := r) (o := o)
               (F0 := F0) (B0 := B0) (BS0 := BS0) (ap0 := ap0);
      clear VS; rewrite ?EU2256; unfold VSN_DEPTH, VSN_W, GLOBALS_TOP, STATIC_SPLIT, kHighShadowEnd, SHADOW_LO, SHADOW_HI, zlength, fmt_ok.
    all: try first [ reflexivity | exact DST1 | exact BY1 | exact HF | exact P1 | exact VAA1 | exact MODEL | exact FPF | exact ROOM
                   | exact ST1 | (split; [exact SSP1' | exact SSP2']) | exact MI1 | exact FRM ].
    all: try (cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; lia).
    - intros m' MU'. apply (args_ok_sp_le _ _ _ _ _ usp); [apply AOK; exact (MUX m' MU') | lia].
    - apply (ictx_munch _ m m1 IC MU1 WM1). intros ?x ?Hx; cbn [in_rl ICR outside] in *; lia.
    - intros p n' H1 H2. apply (chkr_munch _ m m1 p n' (STKC p n' H1 ltac:(lia)) MU1).
      intros ?x ?Hx; cbn [outside]; unfold SHADOW_LO, SHADOW_HI in *; lia.
    - apply (chkr_munch _ m m1 _ _ FMTC MU1). intros ?x ?Hx; cbn [outside]; unfold SHADOW_LO, SHADOW_HI in *; lia.
    - destruct ROD as (R1 & R2 & R3). split; [| split];
        [apply (chkr_munch _ m m1 _ _ R1 MU1) | apply (chkr_munch _ m m1 _ _ R2 MU1) | apply (chkr_munch _ m m1 _ _ R3 MU1)];
        intros ?x ?Hx; cbn [outside]; unfold SHADOW_LO, SHADOW_HI in *; lia.
    - apply (chkr_munch _ m m1 _ _ (chkr_sub m D n D (Z.of_nat (length o)) CHD ltac:(lia) ltac:(lia) ltac:(lia)) MU1).
      intros ?x ?Hx; cbn [outside]; unfold SHADOW_LO, SHADOW_HI in *; lia.
    - destruct RODF as (R1 & R2 & R3 & R4 & R5 & R6).
      split; [apply (chkr_munch _ m m1 _ _ R1 MU1)|]. 2: split; [apply (chkr_munch _ m m1 _ _ R2 MU1)|].
      3: split; [apply (chkr_munch _ m m1 _ _ R3 MU1)|]. 4: split; [apply (chkr_munch _ m m1 _ _ R4 MU1)|].
      5: split; [apply (chkr_munch _ m m1 _ _ R5 MU1) | apply (chkr_munch _ m m1 _ _ R6 MU1)].
      all: intros ?x ?Hx; cbn [outside]; unfold SHADOW_LO, SHADOW_HI in *; lia.
    - unfold frx_cell in *. apply (ro_cells_transport asegs _ m m1 _ _ FRX MU1). cbn [disjoint_from cells_size csize Nat.add]. lia.
    - intros m' MU' WM'. pose proof (MUX m' MU') as MUm. pose proof (wmono_trans _ _ _ _ WM1 WM') as WMm.
      split; [apply (pfcells_munch _ m m' PFC MUm WMm); intros ?x ?Hx; unfold in_PFR in Hx; cbn [outside]; lia|].
      split; [lia|].
      intros usp' H1 H2 H3 H4. apply (VFS usp' m' MUm WMm); [| lia | lia | lia | lia].
      apply (ro_cells_transport asegs _ m1 m' _ _ SLOTS1 MU'). cbn [disjoint_from cells_size csize Nat.add]. lia. }
  cbv beta. intros ms' P. clear VS. unfold vsnprintf_post in P. rewrite ?EU2256 in P.
  destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & m3 & -> & MU3 & WM3 & MI3 & FRM3
                 & FOK & ST3 & SSP3 & DST3).
  replace (ret_pc (Z_to_bv 64 0x4abb0)) with (Z_to_bv 64 0x4abb0) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  (* the interceptor's frames survive REAL vsnprintf *)
  pose proof (rw_cells_transport asegs _ _ _ _ _ FRs MU3 WM3 ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as FRs3.
  pose proof (rw_cells_transport asegs _ _ _ _ _ FRt MU3 WM3 ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as FRt3.
  pose proof (rw_cells_transport asegs _ _ _ _ _ FRb MU3 WM3 ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as FRb3.
  assert (CHK3 : forall n', 1 <= n' <= n -> chk_ok m3 D n').
  { intros n' Hn'. apply chkr_chk_ok. apply (chkr_sub m3 D n D n'); [| lia | lia | lia].
    apply (chkr_munch _ m1 m3 _ _ (chkr_munch _ m m1 _ _ CHD MU1 ltac:(intros ?x ?Hx; cbn [outside]; unfold SHADOW_LO, SHADOW_HI in *; lia)) MU3).
    intros ?x ?Hx; cbn [outside]; unfold SHADOW_LO, SHADOW_HI in *; lia. }
  assert (M2S3 : m2s_cells m3).
  { assert (IC3 : ictx m3).
    { apply (ictx_munch _ m1 m3 (ictx_munch _ m m1 IC MU1 WM1 ltac:(intros ?x ?Hx; cbn [in_rl ICR outside] in *; lia)) MU3 WM3).
      intros ?x ?Hx; cbn [in_rl ICR outside] in *; lia. }
    destruct IC3 as (_ & _ & _ & M). exact M. }
  pose proof CHD as (_ & _ & RIMD & _). unfold region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in RIMD.
  (* the destination's range check and the epilogue *)
  eapply evt_cut.
  { eapply (isnp_walkC RIP usp D n r lo j0 j48 j8 junk);
      first [exact ST3 | exact FRs3 | exact FRt3 | exact FRb3 | exact CHK3 | exact M2S3 | exact MI3 | lia | (unfold kHighShadowEnd; lia)]. }
  cbv beta. intros ms4 P. unfold isnp_ret in P.
  destruct P as (m4 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11 & e12 & e13 & -> & MU4 & WM4 & MI4 & ST4).
  pose proof (rw_cells_transport asegs _ _ _ _ _ DST3 MU4 WM4 ltac:(cbn [disjoint_from cells_size csize]; rewrite ?Nat.add_0_r; lia)) as DST4.
  destruct SSP3 as (S31 & S32).
  pose proof (ro_cells_transport asegs _ _ _ _ _ S31 MU4 ltac:(unfold got_ssp, ssp_guard; cbn [disjoint_from cells_size csize Nat.add]; lia)) as S41.
  pose proof (ro_cells_transport asegs _ _ _ _ _ S32 MU4 ltac:(unfold got_ssp, ssp_guard; cbn [disjoint_from cells_size csize Nat.add]; lia)) as S42.
  apply evt_done. unfold isn_c_post, ivsn_c_post.
  exists e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, Ft, fc', m4.
  split; [reflexivity|].
  split. { apply (munch_trans _ m m3 m4).
           - apply (munch_trans _ m m1 m3).
             + eapply munch_weaken; [| exact MU1]. unfold sub_fp; intros ?x ?Hx; cbn [outside] in *; lia.
             + eapply munch_weaken; [| exact MU3]. unfold sub_fp; intros ?x ?Hx; cbn [outside] in *; lia.
           - eapply munch_weaken; [| exact MU4]. unfold sub_fp; intros ?x ?Hx; cbn [outside] in *; lia. }
  split; [exact (wmono_trans _ _ _ _ (wmono_trans _ _ _ _ WM1 WM3) WM4)|]. split; [exact MI4|]. split; [exact FRM3|].
  split; [exact FOK|]. split; [exact ST4|]. split; [split; [exact S41 | exact S42]|]. exact DST4.
Qed.
End WithRIP.
