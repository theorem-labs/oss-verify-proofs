(** * ZL2W.RtMemchrAXJK — FUZZJ (A1): the harness's memchr at the AX instance (       ,           ;           s4 /
           s4: memcmp and memchr to        ).  NEW.
    [rta_memchr_AXJK]: RtM2FileDefsJK.rta_memchr_cspecJK (g-residue's r-cf6 text, staging/kspec6 701197a6) at the AX
    instance (env := envAX, frame := frameAX, client := clientAX, the link RtEnvAXLawsJK2.glk2, ffr / ffheld :=
    ffrAX / ffheldAX), at RTA_MEMCHR (       : the interceptor's slot, `         `), from the interceptor's own walk
    W5A/A/I_memchrw.imemchr_spec, lifted by ImplJAProofs' JM_evt and JM_ret (RtGlueJ.glueJ_evt's route, inlined, as
                's RtBoundKAX): the runtime state is unchanged, the walk writes only its own frame below sp
    ([sp - 2208, sp)), so ART is kept by I_lift.icpt_after (art_facts' af_frame), env by rebuilding envAXS at the new
    memory, the frame by RtEnvAXLaws.frame_of_munch, and the owned blocks (below lo) are kept.  The answer is
    ZL2L/RtLibcC.memchr_answer's argument ([memchr_answerX], copied).
    The source's runtime class comes from clientAX with the held slot (r-cf4's conjunct: the slot case is a runtime
    frame then, [held_frames] / [clientAX_class_held]).
    Section hypotheses, each an AX-instance obligation already proved at RTBA:
    - AF (RtbaSlotsA.AF_RTBA), AF_IC (RtbaLiftV.rtba_ic), AF_SHW (RtbaLiftV.rtba_shw);
    - MR_mat (JM_evt's);
    - FLAGP: the slot's flag byte lies below the stack window (a corollary of RtEnvAXLawsJK2's ART_flag_place);
    - ART_fr_det (RtIendAXJK's);
    - MSTK: the instance's memchr stack budget covers the walk's 2208 bytes; COSTM: its cost is >= 0. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame ITree Nodes RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA SysStep StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad StrFun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_m2s.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_consts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_qck.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.IcptSpec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_memcpyw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_memsetw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_memchrw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_strnlenw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2Defs RtM2FileDefsA GzCallJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtM2ShA RtEnvA0 RtEnvA5 RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtEnvAXLaws RtEnvAXLawsJK RtEnvAXLawsJK2 RtM2FsA RtM2FileDefsJK.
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

(** a list of intervals all ending at or below B leaves every address at or above B outside *)
Lemma outside_above : forall (L : list (Z * Z)) B x, (forall l h, In (l, h) L -> h <= B) -> B <= x -> outside L x.
Proof.
  induction L as [|[l h] L IH]; intros B x H Hx; cbn [outside]; [exact I|].
  split.
  - intros (_ & Hh). pose proof (H l h (or_introl eq_refl)). lia.
  - apply (IH B x); [intros l' h' Hin; exact (H l' h' (or_intror Hin))| exact Hx].
Qed.

(** memchr's answer as a word: zero exactly when [c] is not among the bytes (ZL2L/RtLibcC.memchr_answer word for word;
    copied, not Required: RtLibcC's      .vo predates live's RtM2Defs) *)
Lemma memchr_answerX : forall A c xs, 0 < A -> A + Z.of_nat (length xs) <= 2 ^ 64 ->
  Forall (fun x => 0 <= x < 256) xs -> 0 <= c < 256 ->
  (bv_unsigned (wz (memchr_res A c (Z.of_nat (length xs)) (zbytes xs))) = 0 <-> ~ In c xs).
Proof.
  intros A c xs HA HAn RX Hc. unfold memchr_res.
  assert (LZ : length (zbytes xs) = length xs) by (unfold zbytes; apply length_map).
  rewrite Nat2Z.id, firstn_all2 by (rewrite LZ; lia).
  destruct (find_byte c (zbytes xs)) as [i|] eqn:F.
  - destruct (find_byte_Some _ _ _ F) as (Hi & (b & Hb & Hbc) & _). rewrite LZ in Hi.
    rewrite unsigned_lit by lia. split; [lia|]. intros NI. exfalso. apply NI.
    unfold zbytes in Hb. rewrite nth_error_map in Hb.
    destruct (nth_error xs i) as [x|] eqn:Ex; [|discriminate]. cbn in Hb. injection Hb as <-.
    pose proof (proj1 (Forall_forall _ xs) RX x (nth_error_In _ _ Ex)) as Rx. cbv beta in Rx.
    assert (Rx' : 0 <= x < bv_modulus 8) by (change (bv_modulus 8) with 256; lia).
    rewrite (Z_to_bv_small 8 x Rx') in Hbc. subst c. exact (nth_error_In _ _ Ex).
  - rewrite unsigned_lit by lia. split; [intros _ IN| intros _; reflexivity].
    apply In_nth_error in IN. destruct IN as (j & Ej).
    apply (find_byte_None _ _ F j (Z_to_bv 8 c)).
    + unfold zbytes. rewrite nth_error_map, Ej. reflexivity.
    + apply Z_to_bv_small. change (bv_modulus 8) with 256. lia.
Qed.

Lemma rng_class_sub : forall (RT : rt_sig) Σ s n n', rng_class RT Σ s n -> 0 <= n' <= n -> rng_class RT Σ s n'.
Proof.
  intros RT Σ s n n' [(p & k & H1 & H2 & H3)|[(f & k & H1 & H2 & H3)|[(H1 & H2)|(H1 & H2)]]] Hn.
  - left. exists p, k. repeat split; [exact H1| lia| lia].
  - right; left. exists f, k. repeat split; [exact H1| lia| lia].
  - right; right; left. split; lia.
  - right; right; right. split; lia.
Qed.

Section MemchrAX.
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
Variable stk : Z.
Variable cost_mc : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> Z -> Z -> list Z -> Z.

Hypothesis AF : art_facts RT.
Hypothesis AF_IC : forall Σ m, ART RT Σ m -> icells m /\ icells_ms m /\ icells_mc m /\ icells_sn m /\ m2s_cells m.
Hypothesis AF_SHW : forall Σ m p n, ART RT Σ m -> 0 < n -> rng_class RT Σ p n -> qc_words m p n /\ region_in_mem p n.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis FLAGP : forall Σ m f, ART RT Σ m -> rt_slot5 Σ f -> rt_flag5 Σ f + 1 <= rt_sp0 RT Σ - STACK_WIN_X.
(** RtEnvAXFs's frames fact (RtIendAXJK's / RtDinitAXJK's [ART_fr_det]): the held slot gives the frames at every state *)
Hypothesis ART_fr_det : forall (Σ Σ' : rts RT) (m : mem), ART RT Σ m -> ART RT Σ' m -> rt_frames RT Σ = rt_frames RT Σ'.
Hypothesis MSTK : IMEMCHR_DEPTH <= stk.
Hypothesis COSTM : forall O A c xs, 0 <= cost_mc O A c xs.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, STACK_WIN_X, USTACK_TOP, RT_STACK, kHighShadowEnd, UTOP, RTA_SEGTOP in *; lia.

(** the held slot: the runtime's frames are this invocation's slot *)
Lemma held_frames : forall Σ c s m FF, ART RT Σ m ->
  ffheldAX (St := St) (rts RT) ARTr frr rt_flag5 c s m FF -> rt_frames RT Σ = [(rcX_ff c, 5%nat)].
Proof.
  intros Σ c s m FF AR (EF & Σ0 & AR0 & FR0 & _). subst FF.
  rewrite (ART_fr_det Σ Σ0 m AR AR0). exact FR0.
Qed.

(** a source range's placement and runtime class, from clientAX at the env while the slot is held *)
Lemma clientAX_class_held : forall Σ c s m O sp tp lo A n,
  glX Σ c s m O sp tp lo -> lo + 64 <= bv_unsigned sp -> clientAX (St := St) c s sp A n ->
  rt_frames RT Σ = [(rcX_ff c, 5%nat)] -> 0 <= n ->
  (A + n <= lo \/ bv_unsigned sp <= A) /\ (0 < n -> rng_class RT Σ A n).
Proof.
  intros Σ c s m O sp tp lo A n GLX LO64 (CL & A0 & AU) FR1 N0.
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  destruct CL as [(H1 & H2)|[(p & k & Hin & H1 & H2)|[(H1 & H2)|(-> & H1)]]].
  - split; [right; exact H1|]. intros _. right; right; left. ul.
  - rewrite Forall_forall in LIVLO. pose proof (LIVLO _ Hin) as (_ & PL). cbn [fst snd] in PL.
    split; [left; lia|]. intros _. left. exists p, k. split; [| lia].
    apply INCL. apply in_or_app. right. exact Hin.
  - split; [left; lia|]. intros _. right; left. exists (rcX_ff c), 5%nat. rewrite FR1.
    split; [left; reflexivity|]. unfold fs_size. change (Z.shiftl 64 (Z.of_nat 5)) with 2048.
    unfold RtM2FsA.rta_ff_size in *. lia.
  - split; [left; ul|]. intros N. lia.
Qed.

Theorem rta_memchr_AXJK :
  @RtM2FileDefsJK.rta_memchr_cspecJK step nexit silent MR RT St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr rcX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr env (frameAX (St := St))
    (clientAX (St := St)) stk glkF cost_mc (ffrAX (St := St)) (ffheldAX (St := St) (rts RT) ARTr frr rt_flag5).
Proof using step nexit silent MR RT rt_slot5 rt_cstatic rt_flag5 rt_allowB stk cost_mc AF AF_IC AF_SHW MR_mat FLAGP ART_fr_det MSTK COSTM.
  intros kcr rrm O A c0 xs Hc.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
    HE HG HP H1 H2 H3.
  cbv beta in HP.
  destruct HP as (-> & -> & -> & BYT & CLI & L40 & (FF & _ & HELD) & RX & HC & A0 & ACC).
  pose proof HG as ((GLX & KC1 & RM1) & CE1).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof (held_frames Σ c s m FF ART0 HELD) as FR1.
  set (n := Z.of_nat (length xs)) in *.
  set (buf := zbytes xs) in *.
  assert (N0 : 0 <= n) by (unfold n; lia).
  assert (LB : length buf = length xs) by (unfold buf, zbytes; apply length_map).
  pose proof CLI as (_ & AP0 & AU).
  destruct (clientAX_class_held Σ c s m O sp tp lo A n GLX ltac:(lia) CLI FR1 N0) as (PLC & RCL).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOS : lo <= usp - IMEMCHR_DEPTH) by lia.
  destruct (AF_IC Σ m ART0) as (_ & _ & ICM & _ & M2S).
  set (chk := memchr_chk c0 n buf).
  assert (CHB : 0 <= chk <= n).
  { unfold chk, memchr_chk. destruct (find_byte c0 (firstn (Z.to_nat n) buf)) as [i|] eqn:FB; [| lia].
    destruct (find_byte_Some _ _ _ FB) as (Hi & _). rewrite length_firstn in Hi. lia. }
  assert (CS : 0 < chk -> acc psegs m A chk /\ rng_class RT Σ A chk).
  { intros CP. split.
    - eapply acc_sub; [exact ACC| lia| lia].
    - apply (rng_class_sub RT Σ A n chk); [apply RCL; lia| lia]. }
  assert (CHS : chk_ok m A chk) by (apply (chk_ok_of RT AF_SHW Σ m A chk ART0); [lia| exact CS]).
  assert (RS : A + chk <= 2 ^ 47).
  { destruct (Z.eq_dec chk 0) as [E|NE]; [unfold UTOP in AU; lia|]. destruct CHS as (_ & _ & RO).
    destruct (RO ltac:(lia)) as (RIM & _). unfold region_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd in RIM. lia. }
  assert (OK : memchr_ok A c0 n buf).
  { unfold memchr_ok. destruct (find_byte c0 (firstn (Z.to_nat n) buf)); [left|]; rewrite LB; unfold n; lia. }
  assert (SEPB : A + Z.of_nat (length buf) <= lo \/ usp <= A) by (rewrite LB; exact PLC).
  (* the walk, from the interceptor's slot *)
  assert (EV : evt psegs (imemchr_post ra (Z_to_bv 64 usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                            (memchr_res A c0 n buf) lo m)
                 (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz c0) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                         t3 t4 t5 t6) F (wz RTA_MEMCHR) fc None m (seg_rom psegs))).
  { unfold RTA_MEMCHR. rewrite ESP.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
    lstep.
    apply (imemchr_spec R_isPoisoned.rip_proof); try reflexivity; try assumption; rewrite ?(unsigned_lit usp) by ul;
      try ul; try assumption. }
  apply (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.JM_evt step nexit silent MR RT St (af_mat_stable RT AF) MR_mat unit (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret tt) s _ _ Σ _ EV).
  intros ms' PO.
  apply (@JM_ret step nexit silent MR RT St unit tt s _ Σ ms').
  unfold imemchr_post in PO.
  destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & EMS & MU & WM & MI' & STK').
  rewrite (unsigned_lit usp) in MU, STK' by ul.
  (* ART at the post: the walk wrote only its frame, below sp and at or above lo *)
  destruct (icpt_after RT AF Σ m m' usp lo _ 0 0 ART0 ltac:(ul) ltac:(lia) ltac:(ul) MU WM) as (ART' & _).
  { intros x (l & h & Hin & Hx). cbn in Hin. destruct Hin as [E|[]]; injection E as <- <-. right; lia. }
  { intros i Hi. lia. }
  assert (HIMG : Forall img_apartA [(usp - IMEMCHR_DEPTH, usp)]).
  { constructor; [| constructor]. unfold img_apartA; cbn [fst snd]. right. lia. }
  assert (HTBL : Forall tbl_apartA [(usp - IMEMCHR_DEPTH, usp)]).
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
  (* the owned blocks lie below lo *)
  assert (OB : forall l h, In (l, h) (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr O) -> h <= lo).
  { intros l h Hin. unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as ([q k] & E & Hq). cbn [fst snd] in E.
    injection E as <- <-.
    assert (HL : In (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr q, k) (rt_live RT Σ)).
    { apply INCL. apply in_or_app. left. apply in_map_iff. exists (q, k). split; [reflexivity| exact Hq]. }
    pose proof (af_live_range RT AF Σ m _ _ ART0 HL) as (_ & RL & _). ul. }
  pose proof (FLAGP Σ m (rcX_ff c) ART0 SLOT) as FLG.
  split.
  - exists u0, u1, u2, (Z_to_bv 64 (memchr_res A c0 n buf)), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m'.
    split; [rewrite EMS, <- ESP; reflexivity|].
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
    split; [reflexivity|].
    assert (AN : A + n <= 2 ^ 64) by (unfold UTOP in AU; lia).
    exact (memchr_answerX A c0 xs A0 AN RX HC).
  - cbn [ms_mem]. rewrite EMS. cbn [ms_mem]. cbv beta.
    pose proof (COSTM O A c0 xs) as C0.
    split; [split; [exact ENV'| split; lia]| exact CE1].
Qed.

End MemchrAX.
