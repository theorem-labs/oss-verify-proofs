(** * ZL2W.RtMemcpyKAX — FUZZJ (A1): the memcpy callee's K spec at AX (            ,           ;           s3,
             s1: against g-residue's restated K spec, RtM2FileDefsJK r-cf2).  NEW.
    [rta_memcpy_AXJK]: RtM2FileDefsJK.rta_memcpy_cspecJK at the AX instance (env := envAX, frame := frameAX,
    client := clientAX, the link RtEnvAXLawsJK2.glk2), generic in the AX runtime fields like RtDeflAXJK.
    The callee is __asan_memcpy (RTA_MEMCPY =        ).  Its walk is W5A/A/I_amemcpy.amemcpy_spec, an evt (the
    interceptor's shadow checks pass, the copy is done, the runtime state is unchanged): the lift is ImplJAProofs'
    JM_evt, then JM_ghost to the post's ghost, then JM_ret.
    - the shadow checks: chk_ok of the destination (a range in the owned block p, rng_class's live case) and of the
      source (from the pre's client range, [src_facts]: clientAX's slot case is rng_class's frames case, because the
      pre's held slot (r-cf4) is the env's runtime frame by ART_fr_det); the length bound is the pre's (r-cf4);
    - the post's writes are the destination and the interceptor's frame [sp - 2224, sp): inside the owned blocks
      and the free stack [lo, sp), so RtEnvAXLaws' AXL_own_write gives frameAX (X = []) and RtEnvAXLawsJK2's
      AXJK2_own_write gives the link at m' (at a ghost with GHeq, reached by JM_ghost + GH_move);
    - keeps: the kept tail of p's block and the other owned blocks are apart from the destination (the pre) and
      below lo <= sp - 2224 (ART_live_place).
    Named hypotheses: RtEnvAXLawsJK2's five runtime facts (ART_live_place, ART_live_disj, ART_flag_place,
    ART_live_ff_apart, ART_user_write), RT_iface's art_facts (AF), the interceptor's two runtime facts (CHKOK = I_lift's
    chk_ok_of, ICM = the cells AF_IC gives), RtEnvAXFs's frames fact (ART_fr_det, as RtIendAXJK), JM_evt's (ARTM_ms,
    MR_mat), the stack budget (2224 <= stk) and a nonnegative cost.  At AX: ffr := ffrAX, ffheld := ffheldAX. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame ITree Nodes RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts plain_halts.Gz.GzEnvLaws.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2ShA RtM2FsA RtEnvA0 RtEnvA5 RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtM2Defs RtM2FileDefsA GzCallJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtEnvAXLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtEnvAXLawsJK RtEnvAXLawsJK2 RtM2FileDefsJK.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_amemcpy OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_qck.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_memcpyw OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_m2s.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.SysStep.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.
(* kitfix4 alias stage: Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
(* kitfix4 alias stage: Module IJP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs expanded *)
(* kitfix4 alias stage: Module IAM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_amemcpy expanded *)
Module IQK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_qck.
(* kitfix4 alias stage: Module IMW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_memcpyw expanded *)
(* kitfix4 alias stage: Module RM2S := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_m2s expanded *)
(* kitfix4 alias stage: Module RIPm := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned expanded *)
(* kitfix4 alias stage: Module SYS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.SysStep expanded *)

(** the two list facts the keep and the munch read *)
Lemma outside_in_X : forall (W : list (Z * Z)) lo hi x, In (lo, hi) W -> outside W x -> ~ (lo <= x < hi).
Proof.
  intros W lo hi x. induction W as [|[l h] W IH]; cbn [In outside]; [tauto|].
  intros [E|Hin] (H1 & H2); [injection E as <- <-; exact H1| exact (IH Hin H2)].
Qed.

Lemma fp_in_X : forall (l : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z)) a, ~ outside (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr l) a ->
  exists q, In q l /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst q) <= a < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst q) + snd q.
Proof.
  intros l a. unfold fp_of. induction l as [|q l IH]; cbn [map outside]; intros H.
  - exfalso. exact (H I).
  - destruct (Z_le_gt_dec (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst q)) a) as [L1|L1];
      [destruct (Z_lt_ge_dec a (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst q) + snd q)) as [L2|L2]|].
    + exists q. split; [left; reflexivity| lia].
    + destruct IH as (q' & Hq' & R); [intros Ho; apply H; split; [lia| exact Ho]|].
      exists q'. split; [right; exact Hq'| exact R].
    + destruct IH as (q' & Hq' & R); [intros Ho; apply H; split; [lia| exact Ho]|].
      exists q'. split; [right; exact Hq'| exact R].
Qed.

Section MemcpyKAX.
Context {CE__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Ceiling.Ceiling} {AR__ : RtMSpecA.AsanRes}.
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
Local Notation glX := (envAXS (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rts RT) ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5
                        rt_allowB).
Local Notation glkF := (RtEnvAXLawsJK2.glk2 (St := St) RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5
                          rt_allowB).
Variable stk : Z.
Variable cost_mc : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> Z -> Z -> Z -> list Z -> Z.

(** RtEnvAXLawsJK2's runtime facts (the ones its own_write reads), in its words *)
Hypothesis ART_live_place : forall Σ m p n, ARTr Σ m -> In (p, n) (livr Σ) ->
  RTA_SEGTOP <= p /\ p + n <= sp0r Σ - STACK_WIN_X /\ apart_shA (p, p + n).
Hypothesis ART_live_disj : forall Σ m p n q k, ARTr Σ m -> In (p, n) (livr Σ) -> In (q, k) (livr Σ) ->
  (p, n) <> (q, k) -> p + n <= q \/ q + k <= p.
Hypothesis ART_flag_place : forall Σ m f, ARTr Σ m -> rt_slot5 Σ f ->
  RTA_SEGTOP <= rt_flag5 Σ f /\ rt_flag5 Σ f + 1 <= sp0r Σ - STACK_WIN_X /\ apart_shA (rt_flag5 Σ f, rt_flag5 Σ f + 1)
  /\ (forall p n, In (p, n) (livr Σ) -> rt_flag5 Σ f + 1 <= p \/ p + n <= rt_flag5 Σ f)
  /\ (forall g, rt_slot5 Σ g -> rt_flag5 Σ f + 1 <= g \/ g + rta_ff_cls <= rt_flag5 Σ f).
Hypothesis ART_live_ff_apart : forall Σ m p n f, ARTr Σ m -> In (p, n) (livr Σ) ->
  rt_slot5 Σ f -> p + n <= f \/ f + rta_ff_cls <= p.
Hypothesis ART_user_write : forall Σ m m' W, ARTr Σ m -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (uivX (rts RT) livr sp0r rt_slot5 Σ) W -> Forall apart_shA W -> ARTr Σ m'.
(** RT_iface's runtime facts, and the interceptor's two (RtbaLiftV at RTBA: I_lift.chk_ok_of with rtba_shw, rtba_ic) *)
Hypothesis AF : art_facts RT.
Hypothesis CHKOK : forall Σ m p n, ARTr Σ m -> 0 <= n <= 2^40 -> (0 < n -> acc psegs m p n /\ rng_class RT Σ p n) ->
  IQK.chk_ok m p n.
Hypothesis ICM : forall Σ m, ARTr Σ m -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_memcpyw.icells m /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_m2s.m2s_cells m.
(** JM_evt's two instance facts *)
Hypothesis ARTM_ms : forall Σ, mat_stable (ARTM RT Σ).
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
(** the instance's budgets *)
Hypothesis MSTK : 2224 <= stk.
Hypothesis COSTM : forall O1 O2 p k off S bs, 0 <= cost_mc O1 O2 p k off S bs.
(** RtEnvAXFs's frames fact (as RtIendAXJK's): the held slot of the pre's ffheld is the env's runtime frame *)
Hypothesis ART_fr_det : forall (Σ Σ' : rts RT) (m : mem), ARTr Σ m -> ARTr Σ' m -> frr Σ = frr Σ'.
Local Notation ffheldX := (ffheldAX (St := St) (rts RT) ARTr frr rt_flag5).

(** the             side of lo / sp, its shadow class, its bounds (the slot case reads the held frame) *)
Lemma src_facts : forall Σ c s m O sp tp lo S n,
  glX Σ c s m O sp tp lo -> clientAX (St := St) c s sp S n -> 0 <= n -> lo + 2224 <= bv_unsigned sp ->
  (rcX_ff c <= S -> S + n <= rcX_ff c + rta_ff_size - 8 -> 0 < n -> frr Σ = [(rcX_ff c, 5%nat)]) ->
  (n = 0 \/ S + n <= lo \/ bv_unsigned sp <= S) /\ (0 < n -> rng_class RT Σ S n) /\ 0 <= S /\ S + n <= 2 ^ 47.
Proof.
  intros Σ c s m O sp tp lo S n ENV CL N0 LS HELD.
  pose proof ENV as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  destruct CL as ([[H1 H2]|[(q & kq & Hin & H1 & H2)|[[H1 H2]|(Hn & H1 & H2)]]] & S0 & SU).
  - split; [right; right; exact H1|]. split.
    + intros _. right; right; left. unfold STACK_WIN_X, STACK_WIN, USTACK_TOP in *. lia.
    + unfold UTOP in SU. lia.
  - assert (LQ : In (q, kq) (livr Σ)) by (apply INCL; apply in_or_app; right; exact Hin).
    rewrite Forall_forall in LIVLO. pose proof (LIVLO _ Hin) as (_ & LQL). cbn [fst snd] in LQL.
    split; [right; left; lia|]. split.
    + intros _. left. exists q, kq. split; [exact LQ| lia].
    + unfold UTOP in SU. lia.
  - split; [right; left; unfold rta_ff_size in *; lia|]. split.
    + intros NP. right; left. exists (rcX_ff c), 5%nat. split; [rewrite (HELD H1 H2 NP); left; reflexivity|].
      change (fs_size 5) with 2048. unfold rta_ff_size in *. lia.
    + unfold UTOP in SU. lia.
  - subst n. split; [left; reflexivity|]. split; [intros H; lia|]. unfold UTOP in SU. lia.
Qed.

Theorem rta_memcpy_AXJK :
  @RtM2FileDefsJK.rta_memcpy_cspecJK step nexit silent MR RT St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr rcX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr env (frameAX (St := St))
    (clientAX (St := St)) stk glkF cost_mc (ffrAX (St := St)) ffheldX.
Proof using step nexit silent MR RT rt_slot5 rt_cstatic rt_flag5 rt_allowB stk cost_mc ART_live_place ART_live_disj ART_flag_place ART_live_ff_apart ART_user_write AF CHKOK ICM ARTM_ms MR_mat MSTK COSTM ART_fr_det.
  unfold RtM2FileDefsJK.rta_memcpy_cspecJK, GzCallJ.call_contractJ2.
  intros kcr rrm O1 O2 p k off S bs COST.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
    HE HG HP LOS SPA FRM0.
  cbv beta in HP.
  destruct HP as (EA0 & EA1 & EA2 & CLI & NLT & (FF & HFR & HHD) & OFF0 & OFFK & (junk & DST) & SRC & SEP & APART
                  & ACCD & ACCS).
  set (O := O1 ++ (p, k) :: O2) in *.
  set (D := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr p + off) in *.
  set (n := Z.of_nat (length bs)) in *.
  pose proof HG as ((GLX & KC1 & RM1) & CE1).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  assert (N0 : 0 <= n) by (unfold n; lia).
  assert (LS : lo + 2224 <= bv_unsigned sp) by lia.
  (* the owned blocks are live, and lie below lo *)
  assert (OWNL : forall q, In q O -> In (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst q), snd q) (livr Σ)).
  { intros q Hq. apply INCL. apply in_or_app. left.
    change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst q), snd q) with (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr q). apply in_map. exact Hq. }
  assert (OWNB : forall q, In q O -> RTA_SEGTOP <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst q) /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst q) + snd q <= lo).
  { intros q Hq. pose proof (ART_live_place Σ m _ _ ART0 (OWNL q Hq)) as (B1 & B2 & _). lia. }
  assert (PIN : In (p, k) O) by (unfold O; apply in_or_app; right; left; reflexivity).
  pose proof (OWNB _ PIN) as (PB1 & PB2). cbn [fst snd] in PB1, PB2.
  (* the held slot is the env's runtime frame *)
  assert (FR1 : frr Σ = [(rcX_ff c, 5%nat)]).
  { destruct HHD as (EFF & Σ0 & AR0 & FR0 & _). subst FF. rewrite (ART_fr_det Σ Σ0 m ART0 AR0). exact FR0. }
  (* the source *)
  destruct (src_facts Σ c s m O sp tp lo S n GLX CLI N0 LS (fun _ _ _ => FR1)) as (SEPS & RNGS & S0 & SH).
  (* the shadow checks *)
  assert (NB : n <= 2 ^ 40) by lia.
  assert (CHS : IQK.chk_ok m S n).
  { apply (CHKOK Σ m S n ART0 ltac:(lia)). intros NP. split; [exact ACCS| exact (RNGS NP)]. }
  assert (CHD : IQK.chk_ok m D n).
  { apply (CHKOK Σ m D n ART0 ltac:(lia)). intros NP. split; [exact ACCD|].
    left. exists (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr p), k. split; [exact (OWNL _ PIN)| unfold D; lia]. }
  destruct (ICM Σ m ART0) as (IC & M2S).
  (* the walk *)
  assert (LZ : length (zbytes bs) = length bs) by (unfold zbytes; apply length_map).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_amemcpy.amemcpy_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.rip_proof ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6 F fc m D S (zbytes bs) junk lo) as AM.
  rewrite LZ in AM. fold n in AM.
  assert (EV := AM EA0 EA1 EA2 STK0 ltac:(lia)
                   ltac:(unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_m2s.kHighShadowEnd, STACK_WIN_X in *; lia)
                   ltac:(unfold UTOP in *; lia)
                   ltac:(unfold D, RTA_SEGTOP in *; lia) S0
                   ltac:(unfold D, UTOP in *; lia) SH
                   ltac:(lia) SEPS ltac:(right; left; unfold D; lia) SRC DST CHS CHD M2S IC MI0).
  clear AM.
  unfold RTA_MEMCPY.
  apply (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.JM_evt step nexit silent MR RT St ARTM_ms MR_mat unit (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret tt) s _ _ Σ _ EV).
  intros ms' PO.
  destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & EMS & MU & WM & MI' & STK'
                  & RW' & SRC').
  rewrite LZ in MU, RW'. fold n in MU, RW'.
  (* the writes lie in the owned blocks and the free stack *)
  assert (FPP : In (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr p, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr p + k) (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr O)).
  { unfold fp_of. change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr p, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr p + k) with ((fun pn : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z => (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst pn), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst pn) + snd pn)) (p, k)).
    apply in_map. exact PIN. }
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr O) m m').
  { eapply munch_weaken; [| exact MU]. intros x (Hx1 & Hx2). cbn [outside].
    pose proof (outside_in_X _ _ _ x FPP Hx2) as NI.
    split; [unfold D in *; lia|]. split; [lia| exact I]. }
  (* env and the link at m', at a ghost the walk's reaches *)
  assert (EG : GzCallJ.envGJ RT (glkF kcr rrm) Σ c s m O sp tp lo).
  { exists Σ. split; [exact HG| split; [reflexivity| intros mo H; exact H]]. }
  destruct (RtEnvAXLawsJK2.AXJK2_own_write (St := St) RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5
              rt_allowB ART_live_place ART_live_disj ART_flag_place ART_live_ff_apart ART_user_write kcr rrm
              Σ c s m m' O sp tp lo EG MU' WM MI') as (Σ1 & HG1 & EA1g & HM1g).
  (* frame: the owned-write law's half *)
  pose proof (proj2 (AXL_own_write (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rts RT) ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5
                       rt_allowB ART_live_place ART_live_disj ART_flag_place ART_live_ff_apart ART_user_write
                       c s m m' O sp tp lo HE MU' WM MI')) as FRAME.
  (* keeps: the tail of p's block and the other owned blocks *)
  assert (KEEP : keeps psegs ((D + n, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr p + k) :: fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (O1 ++ O2)) m m').
  { intros xw Hx.
    assert (XO : outside [(D, D + n); (bv_unsigned sp - 2224, bv_unsigned sp)] (bv_unsigned xw)).
    { cbn [outside] in Hx |- *.
      destruct (Z_le_gt_dec (D + n) (bv_unsigned xw)) as [L1|L1];
        [destruct (Z_lt_ge_dec (bv_unsigned xw) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr p + k)) as [L2|L2]|].
      - split; [lia|]. split; [lia| exact I].
      - destruct (fp_in_X (O1 ++ O2) (bv_unsigned xw)) as (q & Hq & Hr); [intros Ho; apply Hx; split; [lia| exact Ho]|].
        assert (HqO : In q O) by (unfold O; apply in_app_or in Hq; apply in_or_app; destruct Hq as [Hq|Hq];
                                   [left; exact Hq| right; right; exact Hq]).
        pose proof (OWNB q HqO) as (_ & QB).
        rewrite Forall_forall in APART.
        assert (Hiv : In (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst q), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst q) + snd q) (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (O1 ++ O2))).
        { unfold fp_of. change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst q), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst q) + snd q) with
            ((fun pn : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z => (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst pn), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst pn) + snd pn)) q). apply in_map. exact Hq. }
        pose proof (APART _ Hiv) as AQ. cbn [fst snd] in AQ.
        split; [unfold D in *; lia|]. split; [lia| exact I].
      - destruct (fp_in_X (O1 ++ O2) (bv_unsigned xw)) as (q & Hq & Hr); [intros Ho; apply Hx; split; [lia| exact Ho]|].
        assert (HqO : In q O) by (unfold O; apply in_app_or in Hq; apply in_or_app; destruct Hq as [Hq|Hq];
                                   [left; exact Hq| right; right; exact Hq]).
        pose proof (OWNB q HqO) as (_ & QB).
        rewrite Forall_forall in APART.
        assert (Hiv : In (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst q), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst q) + snd q) (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (O1 ++ O2))).
        { unfold fp_of. change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst q), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst q) + snd q) with
            ((fun pn : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z => (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst pn), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst pn) + snd pn)) q). apply in_map. exact Hq. }
        pose proof (APART _ Hiv) as AQ. cbn [fst snd] in AQ.
        split; [unfold D in *; lia|]. split; [lia| exact I]. }
    pose proof (MU xw XO) as EQ.
    split; [exact EQ|]. intros W. unfold wview in *. rewrite EQ. exact W. }
  (* the post at the new ghost *)
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.JM_ghost step nexit silent MR RT (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret tt) s _ Σ Σ1 ms').
  { intros c0 Hc0. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.GH_move RT Σ Σ1 ms' c0 EA1g HM1g Hc0). }
  apply (@JM_ret step nexit silent MR RT St unit tt s _ Σ1 ms').
  subst ms'. unfold GzCallJ.gz_postJ2, gz_post. cbn [ms_mem].
  split.
  - do 18 eexists. split; [reflexivity|].
    split; [exact FRM0|].
    split; [exists Σ1; exact (proj1 (proj1 HG1))|].
    split; [exact FRAME|].
    split; [exact KEEP|].
    split; [reflexivity|].
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ RW') as B. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B.
  - eapply RtEnvAXLawsJK2.glk2_mono; [| | exact HG1]; [pose proof (COSTM O1 O2 p k off S bs); lia| lia].
Qed.
End MemcpyKAX.
