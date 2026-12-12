(** * ZL2W.RtBcmpFAXJK (          ,           ; group JK2, v6): the FILE MODE's bcmp (the v6 front's
    bcmp(name, LIT, K): the caller's name against a .rodata literal) at the AX instance.  NEW.
    [rta_memcmp_fAXJK]: RtM2FileDefsJK.rta_memcmp_fspecJK at lffa_sys / lffa_proc, at the AX instance of
    ZL2W/RtBcmpAXJK (568f1ffc), whose text this is with one change: each compared range is classed by its
    fcmp_rngJK case: the caller's with the slot held (RtMemchrAXJK.clientAX_class_held, as RtBcmpAXJK's second
    range), an owned block ([owned_class]), or one of the two literals below the image top (RT_iface.rng_class's
    image case, and below lo).  The walk (W5A/A/N_cmp.ibcmp_like), the post and the Section hypotheses are
    RtBcmpAXJK's, AF_CMP included (its open ruling stands for this file too). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame ITree Nodes RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_m2s.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_consts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_qck.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_memcpyw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_memsetw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_memchrw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_strnlenw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.N_cmpw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.N_cmp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.N_cmpl.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2Defs RtM2DefsA GzCallJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtM2ShA RtEnvA0 RtEnvA5 RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtEnvAXLaws RtEnvAXLawsJK RtEnvAXLawsJK2 RtM2DefsJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtMemchrAXJK.
(*             the file mode's memcmp K spec and its two literals *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtM2FileDefsJK UA_rt_entry_file.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation psegs := RtImageA.rta_psegs.
(* kitfix4 alias stage: Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
(* kitfix4 alias stage: Module IJP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs expanded *)
(* kitfix4 alias stage: Module LLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA expanded *)
(* kitfix4 alias stage: Module XL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws expanded *)

(** byte values in range come back from their bytes (ZL2L/RtLibcC's zbytes_unz / zbytes_inj, copied) *)
Lemma zbytes_unzX : forall l, Forall (fun x => 0 <= x < 256) l -> map (fun b => bv_unsigned b) (zbytes l) = l.
Proof.
  induction l as [|x l IH]; intros R; [reflexivity|].
  inversion R as [|x0 l0 Rx Rl]; subst. cbn [zbytes map]. unfold zbytes in IH. rewrite (IH Rl). f_equal.
  apply Z_to_bv_small. change (bv_modulus 8) with 256. lia.
Qed.

Lemma zbytes_injX : forall xs ys, Forall (fun x => 0 <= x < 256) xs -> Forall (fun x => 0 <= x < 256) ys ->
  (zbytes xs = zbytes ys <-> xs = ys).
Proof.
  intros xs ys RX RY. split; [|intros ->; reflexivity].
  intros E. rewrite <- (zbytes_unzX xs RX), <- (zbytes_unzX ys RY), E. reflexivity.
Qed.

Lemma word_zero_iff : forall a : word, a = wz 0 <-> bv_unsigned a = 0.
Proof.
  intros a. split; [intros ->; reflexivity|]. intros H. rewrite <- (Z_to_bv_bv_unsigned a), H. reflexivity.
Qed.

Section BcmpFAX.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Variable rt_slot5 : rts RT -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts RT -> Z -> Z.
Variable rt_allowB : rts RT -> Prop.
Local Notation ARTr := (ART RT).
Local Notation livr := (rt_live RT).
Local Notation frr := (rt_frames RT).
Local Notation sp0r := (rt_sp0 RT).
Local Notation ceilr := (rt_ceil RT).
Local Notation St := Prog.PState.
Local Notation env := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rts RT) ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glX := (envAXS (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rts RT) ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glkF := (RtEnvAXLawsJK2.glk2 (St := St) RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5
                          rt_allowB).
Variable cstk : rt_callee -> Z.
Variable cost_cm : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> Z -> Z -> list Z -> list Z -> Z.

Hypothesis AF : art_facts RT.
Hypothesis AF_IC : forall Σ m, ART RT Σ m -> icells m /\ icells_ms m /\ icells_mc m /\ icells_sn m /\ m2s_cells m.
Hypothesis AF_SHW : forall Σ m p n, ART RT Σ m -> 0 < n -> rng_class RT Σ p n -> qc_words m p n /\ region_in_mem p n.
Hypothesis AF_CMP : forall Σ m, ART RT Σ m -> icells_cmp m.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis FLAGP : forall Σ m f, ART RT Σ m -> rt_slot5 Σ f -> rt_flag5 Σ f + 1 <= rt_sp0 RT Σ - STACK_WIN_X.
Hypothesis ART_fr_det : forall (Σ Σ' : rts RT) (m : mem), ART RT Σ m -> ART RT Σ' m -> rt_frames RT Σ = rt_frames RT Σ'.
Hypothesis MSTKC : 4640 <= cstk RCMemcmp.
Hypothesis COSTC : forall O A B xs ys, 0 <= cost_cm O A B xs ys.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, STACK_WIN_X, USTACK_TOP, RT_STACK, kHighShadowEnd, UTOP, RTA_SEGTOP in *; lia.

(** an owned block's range: below lo, and a runtime live block *)
Lemma owned_class : forall Σ c s m O sp tp lo A n,
  glX Σ c s m O sp tp lo -> (exists q k, In (q, k) O /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr q <= A /\ A + n <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr q + k) ->
  (A + n <= lo \/ bv_unsigned sp <= A) /\ (0 < n -> rng_class RT Σ A n).
Proof.
  intros Σ c s m O sp tp lo A n GLX (p & k & Hin & H1 & H2).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  assert (HL : In (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr p, k) (rt_live RT Σ)).
  { apply INCL. apply in_or_app. left. apply in_map_iff. exists (p, k). split; [reflexivity| exact Hin]. }
  pose proof (af_live_range RT AF Σ m _ _ ART0 HL) as (_ & RL & _).
  split; [left; ul|]. intros _. left. exists (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr p), k. split; [exact HL| lia].
Qed.

Theorem rta_memcmp_fAXJK :
  @RtM2FileDefsJK.rta_memcmp_fspecJK step nexit silent MR RT St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr rcX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr env (frameAX (St := St))
    (clientAX (St := St)) cstk glkF cost_cm (ffrAX (St := St)) (ffheldAX (St := St) (rts RT) ARTr frr rt_flag5)
    UA_rt_entry_file.lffa_sys UA_rt_entry_file.lffa_proc.
Proof.
  intros kcr rrm O A B xs ys Hc LXY.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
    HE HG HP H1 H2 H3.
  cbv beta in HP.
  destruct HP as (-> & -> & -> & NP & L40 & RNA & RNB & BYA & BYB & RX & RY & ACA & ACB).
  pose proof HG as ((GLX & KC1 & RM1) & CE1).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  rewrite <- LXY in RNB, ACB.
  set (n := Z.of_nat (length xs)) in *.
  set (l1 := zbytes xs) in *. set (l2 := zbytes ys) in *.
  assert (L1 : length l1 = length xs) by (unfold l1, zbytes; apply length_map).
  assert (L2 : length l2 = length xs) by (unfold l2, zbytes; rewrite length_map; exact (eq_sym LXY)).
  assert (N0 : 0 <= n) by lia.
  (* v6: each range by its fcmp_rngJK case: the caller's with the slot held, an owned block, or a literal *)
  assert (CA : (A + n <= lo \/ bv_unsigned sp <= A) /\ (0 < n -> rng_class RT Σ A n)).
  { destruct RNA as [(CLA & (FF & _ & HELD)) | [OWA | (LIA & TOA)]].
    - assert (FR1 : rt_frames RT Σ = [(rcX_ff c, 5%nat)]).
      { destruct HELD as (EF & Σ0 & AR0 & FR0 & _). subst FF. rewrite (ART_fr_det Σ Σ0 m ART0 AR0). exact FR0. }
      exact (clientAX_class_held RT rt_slot5 rt_cstatic rt_flag5 rt_allowB AF Σ c s m O sp tp lo A n GLX ltac:(lia) CLA
               FR1 N0).
    - exact (owned_class Σ c s m O sp tp lo A n GLX OWA).
    - (* a literal below the image top: below lo, and rng_class's image case *)
      split; [left; ul|]. intros _. right; right; right. split; [| exact TOA].
      destruct LIA as [-> | ->]; apply Z.leb_le; vm_compute; reflexivity. }
  assert (CB : (B + n <= lo \/ bv_unsigned sp <= B) /\ (0 < n -> rng_class RT Σ B n)).
  { destruct RNB as [(CLB & (FF & _ & HELD)) | [OWB | (LIB & TOB)]].
    - assert (FR1 : rt_frames RT Σ = [(rcX_ff c, 5%nat)]).
      { destruct HELD as (EF & Σ0 & AR0 & FR0 & _). subst FF. rewrite (ART_fr_det Σ Σ0 m ART0 AR0). exact FR0. }
      exact (clientAX_class_held RT rt_slot5 rt_cstatic rt_flag5 rt_allowB AF Σ c s m O sp tp lo B n GLX ltac:(lia) CLB
               FR1 N0).
    - exact (owned_class Σ c s m O sp tp lo B n GLX OWB).
    - (* a literal below the image top: below lo, and rng_class's image case *)
      split; [left; ul|]. intros _. right; right; right. split; [| exact TOB].
      destruct LIB as [-> | ->]; apply Z.leb_le; vm_compute; reflexivity. }
  destruct CA as (PLA & RCA). destruct CB as (PLB & RCB).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOS : lo <= usp - 4640) by lia.
  destruct (AF_IC Σ m ART0) as (_ & _ & _ & _ & M2S).
  pose proof (AF_CMP Σ m ART0) as ICM.
  assert (CHA : chk_ok m A n).
  { apply (chk_ok_of RT AF_SHW Σ m A n ART0); [lia| intros P; split; [exact ACA| exact (RCA P)]]. }
  assert (CHB : chk_ok m B n).
  { apply (chk_ok_of RT AF_SHW Σ m B n ART0); [lia| intros P; split; [exact ACB| exact (RCB P)]]. }
  assert (RA : 0 < A /\ A + n < 2 ^ 47).
  { split; [exact (rng_class_pos RT AF Σ m A n ART0 NP (RCA NP))|].
    destruct CHA as (_ & _ & RO). destruct (RO NP) as (RIM & _).
    unfold region_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd in RIM. lia. }
  assert (RB : 0 < B /\ B + n < 2 ^ 47).
  { split; [exact (rng_class_pos RT AF Σ m B n ART0 NP (RCB NP))|].
    destruct CHB as (_ & _ & RO). destruct (RO NP) as (RIM & _).
    unfold region_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd in RIM. lia. }
  (* the walk, from the interceptor's slot *)
  assert (EV : evt psegs (mcl_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc l1 l2 lo m)
                 (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz B) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                         t3 t4 t5 t6) F (wz (rta_callee_pc RCMemcmp)) fc None m (seg_rom psegs))).
  { pose proof (ibcmp_like R_isPoisoned.rip_proof) as HL. unfold memcmp_like in HL.
    cbn [rta_callee_pc].
    assert (EN : n = Z.of_nat (length xs)) by reflexivity.
    assert (EU : usp = bv_unsigned sp) by reflexivity.
    apply (HL ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz B) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m A B l1 l2 lo).
    all: try rewrite L1; try rewrite L2; try fold n; try fold usp;
      first [ reflexivity | assumption | (unfold n; reflexivity) | lia | ul ]. }
  apply (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.JM_evt step nexit silent MR RT St (af_mat_stable RT AF) MR_mat unit (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret tt) s _ _ Σ _ EV).
  intros ms' PO.
  apply (@JM_ret step nexit silent MR RT St unit tt s _ Σ ms').
  unfold mcl_post in PO.
  destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & EMS & MU & WM & MI' & STK'
                  & ANS).
  fold usp in MU, STK'.
  (* ART at the post: the walk wrote only the free stack *)
  destruct (icpt_after RT AF Σ m m' usp lo _ 0 0 ART0 ltac:(ul) ltac:(lia) ltac:(ul) MU WM) as (ART' & _).
  { intros x (l & h & Hin & Hx). cbn in Hin. destruct Hin as [E|[]]; injection E as <- <-. right; lia. }
  { intros i Hi. lia. }
  assert (HIMG : Forall img_apartA [(lo, usp)]).
  { constructor; [| constructor]. unfold img_apartA; cbn [fst snd]. right. lia. }
  assert (HTBL : Forall tbl_apartA [(lo, usp)]).
  { constructor; [| constructor]. unfold tbl_apartA; cbn [fst snd]. right.
    pose proof (shad_lt_top (rta_strategy_tbl + 19)) as ST. unfold rta_strategy_tbl, UTOP in ST |- *.
    specialize (ST ltac:(lia)). lia. }
  assert (SHC' : sha_consts m') by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.sha_consts_munch _ m m' SHC MU HIMG HTBL).
  assert (LIB' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.LIB_A m') by exact (LIB_A_munchX _ m m' LIBm MU HIMG).
  assert (ENV' : glX Σ c s m' O sp tp lo).
  { unfold envAXS.
    split; [exact ART'|]. split; [exact MI'|]. split; [exact STK'|]. split; [exact LOSP|]. split; [exact SEGLO|].
    split; [exact SP0LO|]. split; [exact LOCE|]. split; [exact CEU|]. split; [exact BU|]. split; [exact INCL|].
    split; [exact INCLF|]. split; [exact SHC'|]. split; [exact SHD|]. split; [exact SHT|]. split; [exact LO8|].
    split; [exact APO|]. split; [exact APL|]. split; [exact LIVLO|]. split; [exact FFR|]. split; [exact FFLO|].
    split; [exact FFSH|]. split; [exact SLOT|]. split; [exact SPB|]. split; [exact ND|]. split; [exact ELO|].
    split; [exact FFCLS|]. split; [exact STAT|]. split; [exact ETP|]. split; [exact EFL|].
    split; [exact ALB|]. split; [exact LIB'| exact SPB0]. }
  assert (OB : forall l h, In (l, h) (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr O) -> h <= lo).
  { intros l h Hin. unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as ([q k] & E & Hq). cbn [fst snd] in E.
    injection E as <- <-.
    assert (HL : In (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr q, k) (rt_live RT Σ)).
    { apply INCL. apply in_or_app. left. apply in_map_iff. exists (q, k). split; [reflexivity| exact Hq]. }
    pose proof (af_live_range RT AF Σ m _ _ ART0 HL) as (_ & RL & _). ul. }
  pose proof (FLAGP Σ m (rcX_ff c) ART0 SLOT) as FLG.
  split.
  - exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m'.
    split; [exact EMS|].
    split; [exact H3|].
    split; [exists Σ; exact ENV'|].
    split.
    { eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.frame_of_munch (St := St) c s m m' sp [] _ MU WM).
      - intros a Ha HK _. cbn [outside]. split; [| exact I]. intros (Hl & Hh).
        destruct HK as [CB | [(x & CBx & Hx & ->) | [ST | CELL]]].
        + destruct CB as [Hs | [(p & k & Hin & Hp) | Sl]].
          * fold usp in Hs. lia.
          * rewrite Forall_forall in LIVLO. pose proof (LIVLO _ Hin) as (_ & PL). cbn [fst snd] in PL. lia.
          * lia.
        + pose proof (shad_lt_top x Hx) as (_ & SX). lia.
        + destruct ST as (p & k & Hin & Hp). rewrite Forall_forall in STAT. destruct (STAT _ Hin) as (_ & SP & _).
          cbn [fst snd] in SP. lia.
        + destruct CELL as (iv & Hiv & Hr). unfold ffcellsAX in Hiv. destruct Hiv as [<- | [<- | []]]; cbn [fst snd] in Hr.
          * unfold rta_ff_cls in FFCLS. lia.
          * rewrite EFL in Hr. unfold STACK_WIN_X in *. lia.
      - intros a Ha0 Hlo Hut _. cbn [outside]. split; [| exact I]. intros (Hl & Hh).
        pose proof (shad_lt_top a ltac:(lia)) as (_ & SX). lia. }
    split.
    { intros x NO. assert (XL0 : bv_unsigned x < lo).
      { destruct (Z_lt_le_dec (bv_unsigned x) lo) as [L|L]; [exact L|]. exfalso. apply NO.
        exact (outside_above _ lo _ OB L). }
      split; [| exact (WM x)]. apply MU. cbn [outside]. split; [| exact I]. lia. }
    cbv beta. rewrite <- word_zero_iff. rewrite ANS. unfold l1, l2. exact (zbytes_injX xs ys RX RY).
  - cbn [ms_mem]. rewrite EMS. cbn [ms_mem]. cbv beta.
    pose proof (COSTC O A B xs ys) as C0.
    split; [split; [exact ENV'| split; lia]| exact CE1].
Qed.

End BcmpFAX.
