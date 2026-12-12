(*                        , TRIAL NOT-OFFICIAL (orders-1811): AS/ExitSim :=         's own theories/Common/ExitSim.v IN PLACE (md5         ), Common requires -> AS/; the old text is kept aside *)
(** * Common.ExitSim — reusable trace-semantics infrastructure for
      "exit-only" binaries (no observable I/O before the terminating
      exit/exit_group syscall), built on the star-based LinuxProcessSem.Run
      semantics.

    TRUST BOUNDARY: this file is part of the shared proof library, not
    the trusted specification.  It is image-INDEPENDENT: every lemma is generic over the
    loaded segments [segs] and the exit code [code], so it is shared by all
    exit-only proofs.

    Exit codes and syscall numbers are [word = bv 64], memory bytes are
    [byte = bv 8], and the exit-number dispatch tests are [Z.eqb] over
    [bv_unsigned] (mirroring the Specs.v dispatcher).  [N.land code 255]
    is [bv_and code (Z_to_bv 64 255)].  Stack-offset bookkeeping in the
    overlay lemmas is characterized in [Z] over unsigned values, so no
    no-wrap side conditions are needed.

    STRUCTURE.  An exit-only binary runs a finite, deterministic straight
    line of machine instructions and then executes [exit]/[exit_group].  We
    capture that straight line with an inductive [to_exit segs code ms]
    ("[ms] deterministically reaches an exit ecall carrying code [code]"),
    prove it holds by a [vm_compute]-checkable Fixpoint [sim_c], read it
    as the omni judgment [to_exit_exec] ([OmniRun.exec] with the exact
    trace and exit code as postcondition), and from that one judgment
    derive:

    - [obs_trace] of the run is exactly the prefixes of
      [[ExitEv (bv_and code (Z_to_bv 64 255)) (Fs.fs_observe (in_fs inp))]]  (exit_obs_iff), and
    - the run can NEVER take the explicit error transition
      ([~ reaches_error]; exit_no_error_run).

    The two facts combine into the [Equivalence.equiv] the [Equivalence]
    functor grades (exit_strong_equiv): two exit-only binaries that reach
    the same exit code are observably equivalent (neither errors). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit OmniEquivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs.
From LinuxProcessSemantics Require Import LinuxProcessSem.Vdso.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run OmniRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import SimInv.

Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ExitSim () := KReplay.lz_vm "##YPI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00!smK5State5Model00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes4list!uWTeven!s\N3Run7step_to00!tZ25Logic2eq!s@4!tt,6option00C!tvP8m_haltedK!t#C2C!y?Y>ms_svc_pending!t6D1C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees2AS7ExitSim:is_exit_no!wHO5sstep00K!sZN6config01I!s[V!xX93and!{_/!zO82K!zOW3C!}$@6bv_and!xYZ6ms_gpr!u/<3nat01!tPA7Z_to_bv!~U>Z!~0I1!u<K2Fs:fs_observe!|NQ4m_fs!wpB1K!~cW1!tWQ;with!~&&!#7yY>!#7y&result!#3s=4prod!#3qL3Run?mi_account_stepK!tri1K!trA1C!|o77f_equal!sC88eq_ind_r!sD86!sD%!s`<trans!s`<sym!~P85False!~m:4True!~n4!sB/!u\99!s{$_ind!w3j2!{/X2!tLj3!{=K4Vdso6VdsoF!#;VM!#@n2vdso_entry_fn!skZ5ms_pcI!#4y>!#?>Q=SyscallEffect!uTM!v2$!uJ%fn_sysno!#3fLpecs<s!tG%_spec!~WO9sys_input!#:OKMonad7outcom!{C;3not!#5xP7eff_re!s\R9errno!s^U6EFAULT!s[QJmaterialize_model_accesses!soQG!wt'e!y>$!slT!x#$!yD$post!{dZ:!z,%ram!#<CQ>with_!sd$bump!u'OC!s\$!uq$un!v`$ed!sfO@advance_past_sv!{QP<apply!w:&!uiQ8i!}L'!#F|eB!ss'_!}2+!s}gDexit_dispatch_ok_inv!#E\P!#4m11!#Cl?1!#5qP7MemCopy!#@F=3nat!#M8R6in_arg!s[QD!#Mm&_!#Bu,!y$Rm_kil!z}$!uD;app!xFgA!uX%0!yD,!#?Q73and!#BN3!#QQ+1!#KVW4!vvT!v3%!vv/!#9NY2!vZgJ!{z1no!#3}+".
Open Scope bv_scope.

(* ========================================================================= *)
(* Exit-syscall spec facts, derived directly from the relational spec.       *)
(*                                                                           *)
(* For a SyscallInput whose number is 93 (exit) or 94 (exit_group) the       *)
(* dispatcher routes to [exit_spec], which has EXACTLY ONE outcome shape:    *)
(* halt the model at [bv_and a0 255], no writes, no events.  We read those   *)
(* facts below keep this proof infrastructure independent of the executable  *)
(* checker representation.                                                   *)
(* ========================================================================= *)

Definition is_exit_no (no : word) : Prop :=
  bv_unsigned no = 93%Z \/ bv_unsigned no = 94%Z.

Lemma syscall_spec_exit : forall i m o,
  is_exit_no (in_sysno i) ->
  syscall_spec i m o <-> exit_spec (in_arg i 0) i m o.
Proof.
  intros i m o [E|E]; unfold syscall_spec, dispatch; rewrite E; reflexivity.
Qed.

(** The unique admissible exit outcome exists. *)
Lemma exit_dispatch_ok : forall i m,
  is_exit_no (in_sysno i) ->
  syscall_spec i m
    (Ok (mkEffect (Z_to_bv 64 0) [] [])
        (with_halted (bv_and (in_arg i 0) (Z_to_bv 64 255)) m) []).
Proof.
  intros i m Hno. apply (proj2 (syscall_spec_exit i m _ Hno)).
  unfold exit_spec, set_halted, ret_only, modify, bind, pure. cbn.
  eexists tt, (with_halted (bv_and (in_arg i 0) (Z_to_bv 64 255)) m),
    [], []. repeat split; reflexivity.
Qed.

(** Every admissible exit outcome IS that unique one. *)
Lemma exit_dispatch_ok_inv : forall i m eff m' evs,
  is_exit_no (in_sysno i) ->
  syscall_spec i m (Ok eff m' evs) ->
  eff = mkEffect (Z_to_bv 64 0) [] [] /\
  m' = with_halted (bv_and (in_arg i 0) (Z_to_bv 64 255)) m /\ evs = [].
Proof.
  intros i m eff m' evs Hno Hspec.
  apply (proj1 (syscall_spec_exit i m _ Hno)) in Hspec.
  unfold exit_spec, set_halted, ret_only, modify, bind, pure in Hspec. cbn in Hspec.
  sys_destruct. rewrite app_nil_l in *. repeat split; congruence.
Qed.

(** Exit never takes the error transition. *)
Lemma exit_dispatch_no_unmodeled : forall i m,
  is_exit_no (in_sysno i) -> ~ syscall_spec i m Unmodeled.
Proof.
  intros i m Hno Hspec.
  apply (proj1 (syscall_spec_exit i m _ Hno)) in Hspec.
  unfold exit_spec, set_halted, ret_only, modify, bind, pure in Hspec. cbn in Hspec.
  sys_destruct.
Qed.

(** [in_arg (sys_input segs ms x8) 0] is [ms_gpr ms 0] (a0). *)
Lemma in_arg0_sys_input : forall segs ms x8,
  in_arg (sys_input segs ms x8) 0 = ms_gpr ms 0.
Proof. reflexivity. Qed.

(** [in_sysno (sys_input segs ms x8) = x8]. *)
Lemma in_sysno_sys_input : forall segs ms x8,
  in_sysno (sys_input segs ms x8) = x8.
Proof. reflexivity. Qed.

Section WithSegs.
Variable segs : list Segment.
Variable code : word.

(* ========================================================================= *)
(* to_exit: the deterministic straight line to the exit ecall.               *)
(* ========================================================================= *)

Inductive to_exit : machine_state -> Prop :=
| te_here : forall ms x8,
    ms_svc_pending ms = Some x8 ->
    is_exit_no x8 ->
    ms_gpr ms 0 = code ->
    to_exit ms
| te_step : forall ms ms',
    ms_svc_pending ms = None ->
    RiscvSemantics.step segs ms = MachineOk ms' ->
    to_exit ms' ->
    to_exit ms.

(* ========================================================================= *)
(* sim_c: a fuel-bounded executable witness for [to_exit], closed by         *)
(* vm_compute for a concrete straight-line binary.                           *)
(* ========================================================================= *)

Fixpoint sim_c (fuel : nat) (ms : machine_state) : bool :=
  match fuel with
  | O => false
  | S fuel' =>
    match ms_svc_pending ms with
    | Some x8 => ((bv_unsigned x8 =? 93)%Z || (bv_unsigned x8 =? 94)%Z)
                 && bv_eqb (ms_gpr ms 0) code
    | None =>
      match RiscvSemantics.step segs ms with
      | MachineOk ms' => sim_c fuel' ms'
      | MachineFault | MachineUnmodeled => false
      end
    end
  end.

Lemma sim_c_to_exit : forall fuel ms, sim_c fuel ms = true -> to_exit ms.
Proof.
  induction fuel as [|fuel IH]; intros ms H; [discriminate|].
  cbn in H. destruct (ms_svc_pending ms) as [x8|] eqn:Hsvc.
  - apply andb_true_iff in H as [Hx8 Hgpr].
    apply bv_eqb_eq in Hgpr.
    eapply te_here; eauto.
    apply orb_true_iff in Hx8. destruct Hx8 as [H|H]; apply Z.eqb_eq in H;
      [left|right]; exact H.
  - destruct (RiscvSemantics.step segs ms) as [ms'| |] eqn:Hstep;
      [|discriminate|discriminate].
    eapply te_step; eauto.
Qed.

(* ========================================================================= *)
(* Propositional-execution bridges into [sim_c].                             *)
(*                                                                           *)
(* When the source reads argv memory we cannot [vm_compute] [sim_c]       *)
(* (argv is symbolic).  Instead we chain the per-instruction [step_*]        *)
(* lemmas from [Common.PropExec] one [sim_c] step at a time via [sim_step],  *)
(* and close at the terminating ecall via [sim_ecall_exit].                  *)
(* ========================================================================= *)

(** One executable step: an ordinary (non-syscall) instruction. *)
Lemma sim_step : forall fuel ms ms',
  ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = MachineOk ms' ->
  sim_c fuel ms' = true ->
  sim_c (S fuel) ms = true.
Proof.
  intros fuel ms ms' Hsvc Hstep Hrec.
  cbn [sim_c]. rewrite Hsvc. cbv beta iota. rewrite Hstep. exact Hrec.
Qed.

(** A configuration whose pending syscall is exit/exit_group with a0 = code
    passes [sim_c] immediately.  Scrutinee stays a variable so [cbn] does not
    over-reduce the register lookups. *)
Lemma sim_c_exit_now : forall fuel ms x8,
  ms_svc_pending ms = Some x8 ->
  ((bv_unsigned x8 =? 93)%Z || (bv_unsigned x8 =? 94)%Z) = true ->
  bv_eqb (ms_gpr ms 0) code = true ->
  sim_c (S fuel) ms = true.
Proof.
  intros fuel ms x8 Hsvc Hx8 Hcode.
  cbn [sim_c]. rewrite Hsvc. cbv beta iota. rewrite Hx8. cbn [andb]. exact Hcode.
Qed.

(** Closing the run: at [ms] (svc not pending), the next instruction is the
    [ecall] (0x73); a7 selects exit/exit_group and a0 carries [code]. *)
Lemma sim_ecall_exit : forall fuel ms,
  ms_svc_pending ms = None ->
  fetch_word segs (ms_pc ms) = Some 0x73 ->
  ((bv_unsigned (ms_reg ms 17) =? 93)%Z || (bv_unsigned (ms_reg ms 17) =? 94)%Z) = true ->
  bv_eqb (ms_gpr ms 0) code = true ->
  sim_c (S (S fuel)) ms = true.
Proof.
  intros fuel ms Hsvc Hfetch Hcheck Hcode.
  set (ms1 := {| ms_regs := ms_regs ms; ms_fregs := ms_fregs ms; ms_pc_val := ms_pc_val ms;
                 ms_svc_pending := Some (ms_reg ms 17); ms_resv := ms_resv ms; ms_fcsr := ms_fcsr ms;
                 ms_mem := ms_mem ms; ms_rom := ms_rom ms |}).
  apply (sim_step (S fuel) ms ms1 Hsvc).
  - change (drop_access_report (step_accesses segs ms) = MachineOk ms1).
    unfold step_accesses. rewrite Hfetch. unfold ms1. reflexivity.
  - apply (sim_c_exit_now fuel ms1 (ms_reg ms 17)).
    + subst ms1. reflexivity.
    + exact Hcheck.
    + exact Hcode.
Qed.

(* ========================================================================= *)
(* One-step inversions of [sstep] on the two kinds of on-path configs.       *)
(* ========================================================================= *)

(** From a non-syscall state that steps to [ms'], the ONLY transition is the
    deterministic instruction step; no events, no error. *)
Lemma sstep_instr_inv : forall ms model ms' evs st,
  m_vm_lazy model = [] ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = MachineOk ms' ->
  sstep segs (mkCfg ms model) evs st ->
  evs = [] /\ st = SNext (mkCfg ms' model).
Proof.
  intros ms model ms' evs st Hlazy Hsvc Hstep Hss.
  inversion Hss; subst.
  - (* sstep_instr *)
    match goal with H : mi_account_step segs ms model = MachineOk _ |- _ =>
      rewrite (mi_account_step_no_lazy segs ms model Hlazy) in H;
      rewrite Hstep in H; inversion H; subst end.
    split; reflexivity.
  - (* sstep_instr_fault *)
    match goal with H : mi_account_step segs ms model = MachineFault |- _ =>
      rewrite (mi_account_step_no_lazy segs ms model Hlazy) in H;
      rewrite Hstep in H; discriminate end.
  - (* sstep_instr_unmodeled *)
    match goal with H : mi_account_step segs ms model = MachineUnmodeled |- _ =>
      rewrite (mi_account_step_no_lazy segs ms model Hlazy) in H;
      rewrite Hstep in H; discriminate end.
  - (* sstep_vdso_call: its first premise is the same [MachineUnmodeled] *)
    match goal with H : mi_account_step segs ms model = MachineUnmodeled |- _ =>
      rewrite (mi_account_step_no_lazy segs ms model Hlazy) in H;
      rewrite Hstep in H; discriminate end.
  - (* sstep_vdso_materialization_fault *)
    match goal with H : mi_account_step segs ms model = MachineUnmodeled |- _ =>
      rewrite (mi_account_step_no_lazy segs ms model Hlazy) in H;
      rewrite Hstep in H; discriminate end.
  - (* sstep_vdso_unmodeled *)
    match goal with H : mi_account_step segs ms model = MachineUnmodeled |- _ =>
      rewrite (mi_account_step_no_lazy segs ms model Hlazy) in H;
      rewrite Hstep in H; discriminate end.
  - (* sstep_syscall *) congruence.
  - (* sstep_syscall_materialization_fault *) congruence.
  - (* sstep_exit *) congruence.
  - (* sstep_killed *) congruence.
  - (* sstep_syscall_unmodeled *) congruence.
Qed.

(** From an exit ecall config, the ONLY transition is [sstep_exit]: it emits
    the single [ExitEv] and halts the model. *)
Lemma sstep_exit_inv : forall ms model x8 evs st,
  m_halted model = None ->
  ms_svc_pending ms = Some x8 ->
  is_exit_no x8 ->
  sstep segs (mkCfg ms model) evs st ->
  evs = [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) (Fs.fs_observe (m_fs model))] /\
  st = SNext (mkCfg ms (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ExitSim ()) [] "#':vp%1p%2p%3p%4p%5p%6p%7p'2g0000S10g0017S11g001mS12g002PS13g002nS14Q!s%1g003SS15O1O1O1S16!s/%O1S17O1S18g0048S19g004XS1:O1g005NS1;g006DS1<g006^S1=Q18O1S1>g007@S1?f3!sR$87S1@!sB&AO3Q1<Q!sJ$8YS1Bf5!sJ$9_S1CQ18f3O2S1DO3g00:AS1Ef4!sF$;PS1Fp,4segsg00<DS1Gf7f6O2S1Hf4f3O4Q!sG+Q!ta$=9S1If3Q1Gf<f;O2S1J!tK&9Q1:O1f3f:!s7&;!s2%g00=nS1K!sK/<g00>IS1LQ1:g00>iS1Mg00?_S1NQ17g00@DS1Of?g00ABS1PO2g00AaS1Q!sE%BGg00BeS1RQ!s%6!w=&!s$-2S1SO3S1Tg00CJS1Ug00D@S1Vf>!sF%g00E3S1W!tn$O3!u9+;g00ESS1XQ1G!t]$FIS1YQ1Tf>O2O2!sR$2pB1000!s+/f0Q10Q11!s+'<Q1>Q1?f2O1Q1AO3S1Z!s;'Bf4!s;+[!w'%GCg00HKS1\!sf%O2S1]O1S1^g00HkS1_!wZ&f5f4!w$$IgS1`Q1]g00JoS1a!s^%f3f2O4O2!uD&IQ1Gf6f5O2S1bQ1GfFfEO2S1c!x00Q!u{&fD!u{'Q1XQ1b!s8-!so$9f8O2S1dQ1GfIfHO2S1e!tZ$KOS1f!sK$1!s+$IQ11f0f0i201ci216cfg_msi229!s0$odeln01120000120121122i231epB0123S1gQ1Gf:f9O2S1hQ1GfJfIO2f0O6!t^$1f9fIO3Q!tE&0!tE'0f0f1!t%5!s|'iQ1Gf;f:O2S1jQ1GfKfJO2S1kf1!t#&0f;fK!uk&0f<fLO3f0!s4&=fM!ue%lS1lQ10fN!tH$!t]$>fNO3S1m!vu7MO3S1n!vx-Gf?f>O2S1o!sD%!yD,A!y/&Q!y/$Q1^Q!xh/CO3Q!xc$Q!x^+BfA!x^'!|~0RQ!|y$Q1MQ!|o$Q1OfUQ1PO2Q!{~%pQ1UQ1VfT!{t%!t{'O3S1q!{r+Q!t}&UQ1YQ1pfT!{h%S1rO3S1sO2S1ti242H1pB1124i252H0!s2$5i261H!s1$6i272H4!s2$7i282H3!s2$8!|H%i291m!wh$9!vk&!w/$f0Q1mQ1lQ11fO!|a'!vx2!w:$u!vx0@f?O2S1v!sD'wQ!}//T!}/+x!v~4Uf4!v~5CfB!v~8S!v~6V!v~/y!v~&U!v~5z!v~+R!u'&V!v~$yfU!v~'{O3S1|O2!vu%!vo%!vj%!vd%!v^'!vS%nf0Q1ug00LJS1}!vD3!s6,!vE-Af@O2O1fOO3S1~!z?,S!v?'20!vT,U!s;+1!vT4VfU!vT5DfC!vT%S22!vW24!vW6W!vW-23!vW&V!vW424!vW+S!u=&WQ1YQ23fV!vW&25!#7D%!vT8i2:1l!vS$:Q1wf0Q1~Q1}!v3,BfAO2S26O1!s:$!v2'!yK'!v/,V!v/+7!v/4WfV!v/5EfD!y]7!wi,!v24X!v2/8!v2&WO1O1S29!v5/O3S2:!v5&3!u?&X!v5$8fW!v5';!v59i2;1s!v/$;Q20Q21Q22Q!yX?!#>Y+GfXfWO2S2<f0fTO4!uOLY!uO/=!uO&X!uO%>!x^1?O3S2@!zv0GfFO2S2AO1!s7&Y!ua$=fX!ua'BO3O2i2<3Hss!u\$<i2=3ev!u^%=!u:1WfVO2S2C!#3X'SO4!y%-cO1S2D!s4$!s\/YfX!tw,f0!usNZ!us/E!us&Y!us%F!us1GO3S2H!us0HfGO2S2I!us+Z!us$EfY!us'J!xV+<i2>2st!uk$>!u5-2<!tm+2DO4g00LfS2K!{?$AQ1BfYO1Q!#Dr$!xM$Lg00MDS2M!{a&!sE$Af3O4S2NQ!s_&!s='Q2Lf3Q!st,?fXO1Q2LQ!se&!s6%1Af4O4!sM'!s:'Q2Lf4Q!tX32LQ2NfSO6!s$'!};'AQ2LO3!wr$!sV%>Q1=Q18p-0f0g00M`S2Og00N=S2Pi2?1on10112?000210!s#$!#>U%2Qg00NYS2R!uo&XO2S2Sf0O6Q!sj$O5S2T!xRL[!xR/U!xR&Z!#4|4VO!#BL-e!xC+[!xC$UfZ!xC'WO3O2f0O2pB2!}k$@3Heq!s3$@!u9$<fTf5f0O7!s4+6fOO7i2A2H5!s:$Ai2B2H!#A>$B!s+$4fPf0O6!sl$4!s8$7fO!s828f?!s825f>!s8+!t$%6f0O1!tg%!s0,!t6%f2f1f0f5f4f3O!s:%!tp%8!tV/!s~%!sr%i2C6model'!s6$Ci2D3ms!s3%Di2E!sC%!w~%Ei2F3ms!s3%Ff6!t6%!tB%O7!#HU20O!#7X&X!#7m+!#Hj'2Y!#7m33f2O3S2Zg00OTQ1]O1S2[O!#G4,4f3O2Q26O!#Gq7@!xK'g00P\S2\!s8+IQ1HQ1GfEfDO2S2]O!#FD'1Q!#Fu$8f7O2S2^Q1c!#Fo,7fEO!#Fo-iQ1dQ2A!#F8,9fG!t2&0f:fH!#F8,;!#GS$lQ10fJ!#F3+<fJO3S2_!u77IO3S2`!z_&2\!sg%!vl'?O!#E}>AO3Q!vJ%!#>8/N!|:6Q!|:/a!|:&P!|:3!vj'fM!|1&Q!|1$afP!#NP/!#A`?1!~N'!#E;&!v2$f0Q2_!#E;%K!#E;9!vB$b!v$,!s6$c!#E,/PO!#>`,!v'/Qf4!v'9O!v'6R!v'/d!v'&Q!v'<N!v'&R!v'$dfQ!v'M!u}$2`f0Q2bQ!#D`C2\fKO3S2e!xo,O!|H+f!u|,Q!s;+g!v#4RfQ!v#&S2h!#DAES!v&/i!v&&R!#6C4j!v,+O!v,&S!v,$ifR!v,'S2k!v0?012:Q2cf0Q2e!#>9%2\!#D-/!xL'S2l!uc,R!s;+m!uc4SfR!xd8!#9'=T!uf/n!uf&S!#>W$o!ui1p!ui+!#Cu&T!ui$nfS!#9$&q!xs;!#Cp$fQ2gQ2h!#CpKTfSO2S2rf0fP!#@{<!#PE'!v^$r!#?p+!tE$!#BW1SfRO2S2s!|t+O!#BW'!wD&!sT/UfTO2S2t!sT+!#BR=zO3S2u!tX-{!tX2!#AD/r!s_+2\O!#?e0UO!#A?&!ut$v!#@S&!#L~&!#A:$w!#A:+!s=%Q2v!#A:1TO1Q!se,!#Jn&!#A:0T!sb+!tS52vQ2wfO!#A:7vO3S2x!#A=+2QQ!#@U'!vR$yf0O6S2zQ2OQ!#@S;24O3S2{!vS,!#M^$S2|!#?]+!#?V/P!#?V/Pf6fK!s4&A!s+$!#?J&L!#?J3K!#?J3=!#?J3<!#?J~!s+$E!s+$F!#>p,5!#>p%2XQ!#>L'2Zg00QR!#><%}!{F&=g00RZS2~O1g00SPS30!ye&g00TUS31f4!#4U$@Q2~O1O!#>s,5f4O2Q1GfDfCO2S32O3S3!#?#7BO3S34!wX+!s6%5!sp&2^Q2AO3S36!#>z0dQ2I!x^$3!#QN$1f8fGO3S38!#>w0hQ1ef1O6S3!#;T$0f:fIO3S3!#PW$0f;fJO3S3;!#?$'<fKO3S3<!#?'%L!#?'+=fLO3S3=!u;7!sZ$>Q!#90-@O!#66%3?!#>|8BO3Q!w2,!v`$Q!w$+Q31f6O1O2S3@!v~/!#9F/QQ!#5z,PQ!#5d$S3A!~b$B!#8X9A!#;h'!#>g2!uq&Bf0Q3=!#>j%M!#>j9!v%$C!w|,!s6$DQ1ZQ!#8u74!ubCT!y_3t!u;I!u5$3>f0Q3C!#=wGMO3S3E!wm,!#=b'3F!s;'B!#[c+3G!uC4TfS!uC&S3H!uF<U!uF1S3I!x&25Q!#^]$!#^:&!u`>012:Q3Df0Q3E!#=O8!#=:'3JQ!#a#7T!wFCV!wF3KQ!#5}&f4Q!#\\,!tv8012;Q3FQ3GQ3HQ3I!#<_H2Cf0!#W-$KQ!#Zx&Q2\Q!#Zc$S3K!t,$!#<D7VfUO2S3L!zN+R!#<D;!#U^+!#<;&!#Y`'2\Q!#Y<$!t7-!#;{/C!#;{<XO!#;{&VO2S3M!#;{+!#UP+S3!#V7,!#US%3M!#;?/?fWO1Q!se,!s6%1Af5!#;{-W!sb+5!tS43MQ3NfR!#;{63MO3!#;x22L!#UE%!#;k%!#Yp'2\Q!#YL$!#;P9Sf6!#;P,Sf7fNO7i2G2H!xo%G!#:+4fN!#;81AfM!#;n3>!#;\3=!#;\K8!#;\%!#Rr%!#=0/!#;dN!#SX-6!#;f&~g00URS3Og00V0S3PQ11!s%$!#3Y,!wd$6!}4&!#3F+8!s8/!}@/9f8!}@C:!}@%CQ2~f8!#u7'=Q3OO1g00VnS3Qf9!z<%3O!sI%g00WiS3Rg00XdS3S!t='<Q1QQ17f9O2O3f;g00YZS3TQ3Pf8f7f5O!#va$ZRS3U!t5$8g00ZkS3Vf9!t<$[aS3Wg00\YS3XO1O3!un/9!u\/=Q11!sY$]NS3Yf:g00^WS3Zf;!uF'11!tV%!sU$IQ1vQ1GfZfY!s:+!#5p%:fX!#:s&!#Im$g00_]S3[!uL'BfAg00`SS3\!s9&O1f>O5g00aUS3]f<O1O2O1!sn+IQ1GfCfBO2S3^Q1Gf]f\O2S3_O!#W9032Q1Gf^f]!#w#/Cf!#Wa,0Q1iQ2]Q1Gf_f^O2!#W<,Ef_!t>&0fFf`!#W<,GfaO!#W<&b!#?7+HfbO3S3`!us/CfaO3S3a!uv/Q!uq,2fJQ!ul/GO5Q3]fE!ug&a!zC,?fK!we+!#?d6M!zF7@!z6&MO2S3b!z90Q3QfN!z4+MO2O3S3cQ3RQ!z,,8!z,&NO2S3dO3fPQ!z'%MfLfJO4O3Q!y~'Q3V!su$3WQ!yo'S3!#At,N!u3&S3!#S~$!yu%Q3YfOQ3ZfP!#AQ$g!yn&N!#tg5l!#Q35oQ1PO2S3h!#Q6$3!#Sv&n!#Sv33!#Sv+k!#Q3%oQ1YQ3ifnO2S3k!#Sy%3lO2i2H2H!#Vq$!#xV$G!#@20!#Z6%!#<&7i2I3H1!#y@$Ii2J2H9!s2$J!#B~5!y]$f0Q3`!#B{%c!#B{0fD!yg%m!yS:ff1!yS0H!yS%F!yS&!x^$!#[2,h!wI+n!yV4i!#CXDj!wi%o!yi&!y&$p!yi4O!yi+!x2$S3q!yi1l!yi&OO2S3rO3f7!yi&NfMfK!yi4O!yi3sQ2!yW3PQ3ZfQ!tl%t!yW&O!yW6m!yW6p!#Wd,3u!yT&o!yT5v!yT+l!yT&p!yT$ufo!#Wa%3w!#?_'!yKT!yD%!y>'!#G%$af0Q3!$#,$!u6&c!#F{1!x}3gff!x}0I!x}%G!x}&cO3S3x!}H,g!x}+y!y:,i!s;+z!y:4jfi!#GO'{!y=<k!#;5,!xS$|O3S3}!y=2P!y=+!wp$S3~!y=1m!y=&PO2S40O3S41fl!y@&OfNf6!y@4P!y@242Q!#^4%!y@,QQ3ZfR!y@$43!y@&P!tN$4!#Z41fn!yC6q!yC-45!yC&p!yC44!#jx&;fm!yC&qQ1YQ45fpO2S47!yF$48!yFe!#~N$!~z:e!~zBf0Q3x!$#+-!sd-hfg!sd0J!sd%H!sd%!#Kq/h!#Ac3j!#Ac:kfj!#3kBl!yT-P!#Ac1Q3Q!#OD$!yN$!sD%!yK0n!yK&QO2O3fm!yE&PfOfk!yE4Q!yE1Q!#P<%!yB,RQ3ZfS!#@z,Q!#3Y5o!y<6r!y</9!y<&q!y<5!$>z+9!y<&r!y<$9fqO2S4;!y<%<!y<_!#O,$yQ3zQ3{Q3}Q!|u%!|Z2j!v;$!|>%44!y$:qfp!y$0S!y$%Q!y$%S4=Q!#d%2r!u>%>fo!#c{4fp!vW6s!vW/?!vW&r!vW5!#tP'!ts4sfr!ts0U!ts%S!zu'!w+$s!w+$?frO2S4A!u4%!#PC>1Gfq!}o%CfnQ4=!#PF/!$3>%CQ18!sJ%D!#O_+!#Vs$f2O4S4E!#Ob+!s=%Q4Df2!#Ob/rO1Q!se,!s6%1Af8O4S4F!#Q,+r!se+8!tV44DQ!t8E?fq!t80!s6%1Af9!#QX-q!sb+9!t5Y!uG+4Ffl!#R'+!s$/!#39&AQ4DO3!#g18q!#I1%!#g'5fq!y[6t!y[/G!y[&s!#t9:!yX4tfs!yX0V!yX%T!yX0t!yX$GfsO2S4H!#Dg$!#Sm;mf:fiO7i2K3H11!s;$Ki2L2H!#R$$L!s+$H!s+$!#Sx$!#RL;fd!#S`1IfE!s82JfI!#T+3H!#T+KL!#T+%;f:f9f8f7!#T6'!{|%!#9h$J!u-S!tV%!tJ%i2M4ev!$%2%Mi2N7!$%l$!$%`$N!s+$Ci2O3eff!s3$Oi2P1n!s1$Pi2Q2f!s2%Q!s+$!#UE&@f?f>f=f<!u15!#U[%A!#U['Q3OQ!#UQ%!#UN25!#:W%S4I!#:l+7!#:l:8f7!#:lB9!#:l,7!#:l58!#:l'7!#:l4;!#:l%8O2O3f:!#7W%!uO$!#:l38!#:l1!uI+!#W_/!#:{+9Q3Z!#W?&@!s<$!sI&IQ1oQ2<!s4&!#a$0fVO3S4J!|H&2\!s6%!}H%IQ26Q1Gf[fZO2S4LO!#T71^Q1Gf\f[O2S4M!#T:,Bf[O!#T:032Q3_!#T4,D!#T\$!#T@%^!#T4,F!#TN$lQ10f`!#T4+Gf`O3S4N!u87_O3S4O!u8,!#U7&!vJ$J!vJ+!#Sf6L!#Sf>L!xK6M!xK+L!xK5!#S`&M!xK$O!xK&LfK!#S]5M!xK;M!xK9NQ3ZfO!xK3!#68/j!#685m!#68-P!#68%l!$'K;i!#5c%mQ1YQ4Pfl!$'K1!#Lsa!#S33!x\$f0Q4N!#S3%a!#o09!xl$Q!xR,!s6$R!#Rh/f!~2;g!#ReDh!v-$3bO3Q!#X}2jQ3d!#R0,MfL!#R0&eQ!#XE1g!wa<k!wa6n!wa/S!wa&m!wa<j!wa&n!wa$Sfm!waq!w[$4Of0Q4Q!#qYGaO3S4T!zv,e!#6f'U!wZ,!#QE'4V!w]4hfg!#Q0&4W!w`<i!w`%pO3S4XQ!#Vw2kQ3rO3fj!#Vm,LO4O3S4YQ!#VT4t!wf,S4Z!wi2:Q3jO3Q3l!#N~g4Rf0Q4T!#rg8!zh+!#ZR7h!zk7oQ3|O3Q!#SX2lQ40O3fk!#Io,M!#Io,!us-43!z[;!xQ+!#X^,9Q!#XH`012;Q4UQ4VQ4WQ!x#%!wY+4Z!$1aKpfoO2S4[f0fl!$02;!#TI+Q2\Q!#T1,!#tC7ofn!|n,fk!#t@;4!$M\+!$1U<!#OV+!tI$<!#K8=4[!s\+!#tU1!#K5-!ue$\!#K533O4S4]!#Hl4\!$1R/B!#I{$!se+B!#I{,S4^!#K5+!#I~&\!#I~6\Q!t8E?fp!t80!s6%1Af:!#K5-p!sb+:!t5Y!uG+4^fk!#K5C\O!#K534D!#K-:!x1,@!x10B!#Il=lf;!#v[,lf<fg!s4&K!s+$!#ImNb!#Im3a!#Im3H!#Im3G!#Im~!#ImR!s+$M!s+$C!s+$O!s+$P!s+$!#IB0!#I@B@!#I@+!#5|'1O!#92&_!s;'Bf3O!#={94f3!#={B5!#I/,3O!#w7$bRS4`!sj'!tb$O!$4T$IQ1HQ2!$JE&!#?t1F!yI-!s3+IQ1hQ1kO!$Lo1jQ1GfLfK!#t\/:!$k\$!$4s-JQ1GfMfL!#t\/<!$jn'0f=fN!#GN,>fOO!#GN&P!#GN+?fPO3S4a!u+7OO3S4!$Ip,O!t%&!w4$BO!#GN>D!#GN>DO2O3Q!ve,7fFfE!#[c3VQ2?!vU'fU!$'Y-!#<@@!#9n+!#Dk2!uy$f0Q4a!#Dk%Q!#Dk9!v1$c!uo,!s6$dQ1ZQ!$cw7!#D\CX!y_-E!us2Yf6fF!us4WQ2!$R'&;fVQ!$]o,!usJ!#B}$bf0Q4c!#B}GQO3S4!#wQ,!$ik'4!$LQ,W!s;+!$LQ4XfW!#B}'h!v%<Y!v%-F!#k;$i!v+-ZfYfGO4S4j!v/26Q!$[w+fWQ!$[[$!v/I!#B>$df0Q4!$LP9V!#3'-!$1M,O!#3=4YfX!x\CZ!uY-G!x\2[fZfH!$d_M\!#Ij-k!#Ij%[!#Ij;5!#Ij%\Q1YQ4kf[!#Ij1!#B`CfQ4gQ4hQ4iQ4j!#BTH4Mf0fX!uJN]!uJ/l!uJ&\!#`';2\!uK&]!uK$lf\!uK2!#C<44!$8P+W!#C6;3_!#C6E!u45^!u4/m!u4&]!#hn4n!u75^!u7$mf]!#x{%4o!#D,>M!#D,:Bf]O!#D,&[O2S4p!#CF+!s@$Af5O4S4q!#CF+!s=%Q4p!$8x/?f\O1Q!se,!s6%1Af6!#Bs-\!sb+6!tS44pQ4qfW!#B<7pO!#fK9\!#fK<!w>>_!w>/r!w>&^!w>5s!w>5_!w>$rf^!w>'t!#C:=Xf7!#C:,Xf8fS!s4&!#@~$!#Bz6R!#BV1GfQ!s82Af@!#Bz3?!#BzK7!#Bz%!#Br+!tN%!#BZR!#BB0!#B228!$g[&8Q!$:t3!#d:3!x8$5!#7g$u!#]l1f6O3S4v!#XQ'5f4f2!#Pt$!sm%!#]<+6Q3Zf7!#6/&11!sy%!sK$I!#AA%P!#~[%4w!y?-f6fN!xW+!xT$g00cRS4xg00dOS4yf=f:O2O1f8!s+$N!s|,Gf>f=O2S4zQ2sO3S4{!#B_0oQ2rf0O6S4|!sY$1f>f!z4$}!#B_0vQ2tf1O6S4!#E[$0f@fUO3S5!#BQ&AfVO3S51!#Bb'BfWO3S52!#Be%X!#Be+CfXO3S53!uY/?!sT%4!u\/Q4xQ4yf2fC!uL$A!s+$W!#:X+?fFO!#=9%55!wy,4!wy+FO2S56O3S57!w|15fGO3S58fH!w|&FfEfC!w|$!sp&!w|,GQ3Z!#~E$S59!x#&F!#{_5^!}~6a!}~-5:!}~&`!}~45;!#:s']!}}&aQ1YQ5:f`!}}&5<O3S5=O2S5>!#>HH!#DF9!w]&?f0Q5!#GI$1fY!$6C1@!wg%@!wS6\fD!wM$BO!$?D%S5A!#bG/^!wD+GO2S5BO3S5C!wD1_fHO3S5Df4!wD&GfFfD!wD$!xH+G!xH+E!wV2HQ3ZfI!wV%F!wV&G!wV6_!wV6b!wV/!#v%&a!wV5H!wV+^!wV&b!wV$Gfa!wV'IO3O2S5J!wSO!wM$54f0Q5@!$4U-Y!#Ex1!w7/]fE!w1$!{j%YO3S5K!vE,]!vE+L!wI,_!wI+HO2S5MO3S5N!wI1`fIO3S5Of_!wI&HfGf3!wI1H!t&+P!wI2IQ3ZfJ!wI%Q!wI&HO2O3S5R!wL2`!wL6c!wL/!#fZ&b!wL5T!wL+_!wL&c!wL$Sfb!wL'UO3S5V!#GCO5Af0Q5K!$'{/!w1%^!~6$1!{H%!#GZ/^!v%+W!w,,`!w,+I!ur%X!w&1afJO3S5Yf`!w&&IfHf^!w&1IO!#HI,!w#,JQ3ZfK!#8x,I!{G6a!vy6d!vy/Z!vy&c!vy5[O3S5\!v|&!#Go&d!v|$Zfc!v|']O3S5^!#GuI5LQ!y|%!yl2]!#6U$PQ5R!w:6cfK!w:$I!t@%_Q!$/z2dfcO2S5`fa!$/z5b!uy6e!uy/!$y]&d!uy5b!#<A0!t^&efM!t^$!td$!v6&e!v6$afd!v6'c!$/b@cfbO2S5df`Q5_O4!#D#%!w5'!t=0dfL!t=$J!t=$5]O3O!#;w$8fMQ18Q1Ef0O1i2R1b!t8$RS5eQ1f!yT$8!s+$=!s/$8f0f0fc!%-u4i2S1!%27$S!zk&!tj$f!s3&MO2S5g!#Fi%5fQ1BfdO1Q5g!#H4+!s6$ff^O4f4!#Ft'8fbf!$YP&8fc!ty/T2x!#9h$TS5hf^!$XO,6g00eHS5i!|3-dfMO3O1S5jg00f?S5k!s@16Q1EQ5jO1g00gVS5l!sb-efNO3S5mfdfMfLfbf0f4O7!y9&3PfMg00hoQ!%O|&im!xo&\!t}$9Q12Q13Q!%T+'2!#Ha%!sE%8!xY%nQ5nQ1Wg00jK!sF-g00kCO2O1O6S5oO3S5p!zY'1fLQ1Y!zN%g00kbS5qQ5!#ya,!y^$3!{,2!#Op'2O2!u8,NQ!t'%r!t',M!t'+Q5q!v'-ffOO3S5!$8`,fe!#4E$t!t9/c!t9/Q2O!#C5$3PfP!t9&u!t9,P!t9:ifRO3!t6-h!uF3f!t30!sv+Q!sv:jfS!sv0i!u-%v!sy/g!sy,!u++11!$~?$!sy6l!%E@$!sy+k!tq3j!sv-1}Q11fUQ11Q2X!zy$CS5wf<!t&:n!#EZ$!t&+mO2S5x!#bv'>Q1?Q5x!#8#'!#O|$?!ss:o!$Z@$PO2S5y!#4c%zfn!zK%>!sw%f0!sq$!th$?S5{f0!}t%Q5zO2S5|g00lWS5}Q!s`&!tV'5|!tQ0!sY$!tQ6pfY!uF/O2!#3^'p-0f0Q2PQ2O!%;W;5~Q2RQ1A!#RD,2Of0O2S60!#Q$,7!s+%i2U3_H!sb%Ui2V2H!%O4$Vf1f0O2n210!t,&1!t606i2W2_!#QK$W!sR+1!sR52128i2X3Hxe!s3$XO!%:g$<f_f6f[!#R<CZ!#R<3A!#R<3D!#R<3C!#R<~!#R<7!#mp$!$8L%!s+$!#mv$T!s+$!#RT&!#mh:<!#R\3!#EV,>Q1?!%\d+6!s;+B!$fd$CQ18f!%Kf$!#@}/7f5O3f6!#>8%4!%\L%3Q!sg&!#@k+5Q3Z!$x#$!$6H4hQ1GfN!$_B%62Q3CQ3D!sC'Gf=f<O2Q1GfQ!$Q;%6!#mf04zQ1GfRfQ!#Yl$S6!#P^$1f=fQO3S65!#R30oQ2sf1O6S6!#mi&?fSO3S6!#io$0f@fTO3S68!#R3'AfUO3S69!#R3%V!#R3+BfVO3S6:!#3k,!#3i&!sZ%!#D}$;Q2\!#4J$!w0'E!w0+<!w0,!#Qz+EO2S6=O3S6>!#Qz2FO3fG!w6&E!%SN%3S6?Q!sp&!w9,FQ3Z!$W|$!$0S;\Q!#\<+f[Q!#[}$S6@!#H$H!#P{9!vM&Af0Q6:!#P{%WQ11Q4JQ4K!#PF/\O1Q56O3S6B!u^1]fGO3!#P9'F!%R}$S6CO3S6D!#T]159!uV<]!#DY5`!#DY,6!%Mx&_!#DY36!#u$'f!#_L&`Q1YQ6Ef_!%9/'6G!#nrU6;f0Q4J!#nrGWO3S6H!yN,[!yN+!#]E,]O1Q5BO3S6J!vd1^fHO3f]!#Sw,EO4S6KO3S6LQ!#Sk05F!$2%,6M!vg26Q5;O3Q5=!#nQPKf0Q6H!#nQ8\!uA+N!uA,^O1Q5MO3S6O!#V=2IO3f^!#K%,FO4S6PO3S6QQ!#Qc05Q!$1OC!#UC,5Q!#U,$!uNC012;Q6IQ6JQ!v[%6M!$1'KbfaO2S6Rf0f^!#kP;!#RY+Q2\Q5U!}B%S!tN$!$1-7af`O2S6T!#3y']!#ly;5d!sK+!#ly<5[!tO0]!#L_=6R!s\+!#l&$TQ6S!#L2'!#Ku>b!#?;9!#Kp&!vG$UQ!#Kf'6UQ1Bfc!#Kf1cO1Q6Uf]O4f5!#Kf,a!#Kf,bQ5hf]!#KP-Q!#KK/cf!y~$VO1S6WQ!#KI+c!#KI+6WO1Q!#KD/dfNO3S6Xfc!$@E$f0f5!#KD$!#J&8Q5qQ6!%`8,fc!#Ej2K!#G]-S6Y!#Gb$!#IsFe!$$=$!#K$<L!#4}-Z!#Ip&!#IcFh!#Ic1g!#<f$[!t+/O!t+/\!#IiFi!#Ii1!#Ja3P!sy/]!#IiFk!#Ii1j!sy3S!#Ii55wf=!sv:m!#I]0S6^flO2S6_!#I`06_O!#I`Hn!#I`'!sv&`fm!#UL$!#IG+6!}|$aQ5}Q!sE&!t8'6a!#IBGo!#IB3!#Hn2!#Hd6!}+$U!s+$!#HWC!s+$!#HQC!#HJ1^!#sn/^f8fY!#HXCX!#HX3W!#HX3C!#HX3B!#HX~!#HX=!#HR<!#HP8;!#HP;8Q4IQ!#sm$!#s]13!#Cf$b!z;+!$Yu$!%|f&>g00mZS6c!%0\+!#sM/g00nQS6dQ1:f7!#AD'f6!#A-%8!$#{4!#s}2f=f9O!#sg&4{Q4|Q4}Q4~Q50Q51f0Q!#rL0!#r@/Q!tG%@!tG,!$h~&AO1O1S6e!tJ2WO3S6f!tM02!#n5%W!#q^$!#r4$58fHQ6CO!#Gy,F!#Gd'DO2S6g!sB+6c!#mo'Q!#pV[!#pJ?!u]&A!u],@!u]&B!u]%h!u]2XO3S6i!u]0\!#l[%!sA$jQ1ZQ!#pP$5Df4Q6K!u`/GO1Q6=!uV/!#k|&Q!#nYU6ff0Q6i!#@Z-!uE%B!uE,A!uE&C!$-B6!{&'!uC-]!#s7%YO3S6k!#gL1!#C;$!%Xx'!#n2$!#I|$m!uI,!#jC&S6n!#Eb4TO3Q!#lpQ6jf0Q6k!#h\-f^!#pu$Q1;Q5WQ!#l9$!#l%1G!#l%45B!wA/!$^L+K!y$5J!va,I!va&K!y$%!%ZQ/O3S6p!#B]$!#k@Q6lQ6mQ6n!x+5I!tI,H!tI&J!tI%q!tI3r!x2,!#D_+`f0f`!#DY3!t&%K!t&,J!t&&L!y05S6sQ!#k72fe!#ir$Q!#jm3=!#F+06rf_O!$vc/fd!#kf$S6tQ!#mF2efdO2Q6s!#F[5!u$%L!u$,K!u$&M!{27!#P<3f!#=S-!%-w&e!sa7!u[-f!#mf$!s4'Q1YQ6ufe!$7<7!#G|-5`Q6pQ6tO4!#Gq%N!#Gq?d!#GqAcO2S6v!s3&NO2S6!%\z&6vQ1BfeO1Q6w!#G{+!s6$vf_!#G{1c!#8`$}Q18fdQ5hf_!%rf,6Q5iQ5mO1S6x!#Gk,efN!#Gk'x!#Gk$5!s<$fMfL!#G[,r!s+$tQ6Z!#iz0O!#hg$6y!#E++N!#BA9gfP!#A4-ff!#D12M!#H0-!y48!%n7+fM!xQ&O!y4Hh!y4/z!sa&g!y4BhfO!y4-h!y4$zfg!y4,!#ke'Q!u|$!vA$vQ6]!u4,1!%lB$!#G77TO!#G7?Q!#G7-!v&6!&7~+fQQ!%h$0!uy8l!uy/{!uy&k!uyBlfS!uy-l!uy${fk!uy311!%i0$!#Hw7V!u^0l!u^3T!#Io18Q5y!|J$<!#\~%!s}&f0!sg%oO2!#k4%Rf1Q3hg00nn!#H0+X!{5%!sc$VQ3kO3!$'R,!t9'!#6F54C!vv&0!vv,VQ!&-F0O!%km&qfX!uw$!#4r8!$>2+fWQ!&+;0O3!$^v-!ss%rfY!w&$!$_%3M!$_%0!t'$!u8,!t1'UQ!&2d2!s~&pfW!ts'lQ11Q47Q1!uh0>!sy;W!y4&0!y47!u&&0!t&'!#<`&1O1Q2SO!#<`,2!#<`=!tC5!$%F&3!~/Hu!{4/|!sa&t!{4Buf3!{4-u!{4$|ftO2S6}!#:P$~O!$fx07!wU-C!yD6!u=5V!tZ%Q47!t[648!vP-Q4;O1!&-z%!vQ&Q4!&C}+!#Qf&4HO!#ss0CQ18fZO2S70!#s}&f!#Gx%Q4GO2S71Q5}!%'V%!#QY'7!#HC&!%QE%!#:J:[!#:J;7!#Rf'|O2S72!#:-%72Q70f0O4!#9_%!#kd$8fYQ4G!}3&8Q6|!t1$!#>I-vfuO2!vd;0!vd&!#3Z'1Ofv!xa-73fuO2S74!z`<vQ74!za2!st0w!st/5fvO2S7!#pP+1O2S77!zyK2!t|6x!t-/8fwO2S79!{A?7!&=q&w!{+BxQ79!zl$7:Q7:!zo+!zi&i2Y5code!w|%Y!w:1uft!w:<Q!|U'Q6}!tP66~!vh/7!#oi'Q7!$b-%10D!vI/!uN,!%DG%Q76!s}3S7;!sN5fv!sM5<!uy2wQ76!uy%=Q7=O3S7>g010_S7?!tO+7<O2Q7?Q1;Q7=O2!#7R8!u|+7;O3Q!t6$7>O2!&Q3$!#X`&Zf0f3f2O8i2Z5Hcod!#z[$Z!sE$!#Xq-<fXf1f0f?f>O9!s8&Vf1f;O!#Zi$Vi2[4H!&?g&[!s+$!#Zq21!#|J4\4H!%2\&\!#Zy11!#Zy8!tJ&`!#Zw/`f8!#|QWY!#|Q~!#|Q[Y!s+$!#Z}B!#|QT!#[#&!#Zg'6c!#Zg+62!yX4f6!{%%g0119S7@f!{,'!#8N5fL!{-2<!$O9%LO3Q63Q64Q65Q66Q67Q68f0Q!#zi0!#z]0!tL%?!|O&7@f>!tG&@!tG6UO3S7A!tJ02!$N1%UO3Q6<Q6>Q6?!ui,E!#5a'CO2S7B!#5a2f[Q!$[^+fZQ!$[G,!#U7:!%w>6!#ys5!uY4@!uY,?Q!#\w3VO3S7C!uP0Z!#\w%!sA$DQ1ZQ6BQ6D!uS,FO1Q6gO3Q!#|/%!u$D!tz$7Af0Q7C!#Tp4A!to,@Q!#\12!yp,!tp-[!#\2%WO3S7E!#t[+!tp+!#\$&S7F!w>25Q6FO3Q!#zo'!u2>012:Q7Df0Q7E!#TO/\!$G'+6NQ6OQ6Q!tI,!#['&!#FY7H!ua,!$Mw&I!z,5S7GQ!$RT,4Q5<!y4A!#wY07F!w&5G!tG,F!tG&H!tG7H!w6,!#uZ+Tf0!#vq$!uH6I!t#,HQ!#Yi37I!#yx,!v\&b!$CV&!$P3$7!#`X$!#xG7`f_O2Q7Hf\!#Xq1a!$G9%7KQ!#Xq/6RQ7I!#Xk;J!tz,IQ!#]02!#z5-!t3%!$HL%!#z@%!tt-!#xo/TQ7GQ7K!#xj$7J!#Ww%L!#Ww?a!#WwA`O2S7L!s3&LO2S7M!#Ww%7LQ1BfbO1Q7!%yH,!s6$Lf\!$E\1`f!&O?&8faQ5hf\!%v],!#xt1bfLO3O1S7N!#X+,!s;%6Q1EQ7N!#X+$6Vfb!%?>$!$E#2L!#Ts'1<Q!&D4$!#xk-!&`b,fb!#Q{2J!wP-!#Xn%5pQ6Y!#uq$!#Xl-O!#Xl;QO!#Xl?N!t1/Q1KQ6[Q6\!#vz-!#Vi:j!#Vi1i!t%3!#~b'!w4&1fT!#70&!~q$0O1Q2v!#K3%C!$Aq;l!#UA1kO2S7O!#w7,6cQ7O!#9O'R!tU%}!s@&!#wQ$!#LV+2y!#LL'0Q1Ag011oQ!#x5$O6Q2xQ!&:h$!#v0/G!s+'!#v0~2<f]!%~i/]f7fX!s4&!%~c6!#v&2A!#v&37!#v&_!%~c]i2]3sig!s3$]!s+$!#v/c!%-1277!$?224f2O3f3g0132S7PQ3P!z8$33Q34Q35Q36Q37Q38Q39Q3:Q3;f0Q!&9f03=Q!&9C$3?!t;,!$<D+@O!$@N35fAO3fBQ!t=,!#<E0PQ2jO3Q!&J?@!#l\%!#@M+!&8Y5!$@b%!$;B,R!tf+A!tf5SfBO3f4!tf-!&:<%!tO>!&7yJ3EQ!&7Z3!tV$BO2O3S7Q!tY1TfCO3fS!tY,S7!$`~24!&IR%s!vD?!&74;3J!t[,TO1Q7B!v+3UfDO3fT!wl1!&I9&f3!&I8-!#?$63FQ7QQ7R!v3?!#;@+3Lf0fRO4Q2|!sl$!#=X4!&K,,Q!$6p;2!%@{0!&7;/!#<W-!&72+!$6H'2|g013j!uw-WfFO3S7SfV!#<v%F!#<v?V!#<vAUO2S7TQ5!${5&7TQ!%-y%56!#<l+WO1Q7TfQO4f3!#<l,U!%7E$}Q18fVQ5hfQ!%<2,6Q5iQ7SO1!#<\,!u3$O6!'#^$!tV$<fR!&J=/Rf6fM!#4N/!&5_:7!&5_38!&5__!&J=Z!#5S0!#5I-6i2^2msi2_5modeli2`2x8i2a4coden10412012:12;000010;7112^12_12D12C0!s#'5!s=&!s7+6!s73000A!sb+Q12P12O12C12N12=0!s#=@!s[8!sX?8!sX,!s@2<!s@+`!tL>;!sL5!sI3!so6=12a!sL2!so712]!sI/6!sI,!s:+Q1I!~H,!$EZ$If2Q1j!#A#02f9!#GR&!s2'!#5>/;!#h@5>!#`_-!&l;&=!#`::f:!#HS%>Q1YQ7Uf=!#yK/!}_$!s+/012;!s+$:!s+$0Q2^f5f4O3f0Q7?!uM$d!#]f%!tr&6!#]u&!%#O$!{R-<i2b3Hx!{?%bi2c4Hsvc!s4$ci2d2Hh!s2$d!s+$>!s+$=!s+$`!s+$_!s+$^o").
Qed.

(** A run cannot leave a halted config. *)
Lemma star_halted_nil : forall c tr c',
  m_halted (cfg_model c) <> None -> star segs c tr c' -> tr = [] /\ c' = c.
Proof.
  intros c tr c' Hh Hstar. inversion Hstar as [|c1 evs c2 tr2 c3 Hss Hstar2]; subst.
  - split; reflexivity.
  - exfalso. destruct c as [ms model]. cbn in Hh.
    inversion Hss; subst; cbn in Hh; congruence.
Qed.

(* ========================================================================= *)
(* The omni reading: one induction over [to_exit] gives the exact trace,     *)
(* termination and error-freedom at once.                                    *)
(* ========================================================================= *)

Definition exit_post (fs : Fs.Fs) : post :=
  fun tr o => tr = [ExitEv (bv_and code (Z_to_bv 64 255)) (Fs.fs_observe fs)]
              /\ exits_with (bv_and code (Z_to_bv 64 255)) tr o.

Lemma to_exit_exec : forall ms model,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  to_exit ms ->
  OmniRun.exec segs (mkCfg ms model) (exit_post (m_fs model)).
Proof.
  intros ms model Hh Hlazy Hte.
  induction Hte as [ms x8 Hsvc Hx8 Hgpr | ms ms' Hsvc Hstep Hte IH].
  - (* te_here: the one transition is the exit, into the halted configuration *)
    apply (exec_step_only segs _ _
             [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) (Fs.fs_observe (m_fs model))]
             (mkCfg ms (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model))).
    + replace [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) (Fs.fs_observe (m_fs model))]
        with ([] ++ [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255))
                       (Fs.fs_observe (m_fs (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model)))])
        by (cbn; reflexivity).
      apply (sstep_exit segs ms model x8 (mkEffect (Z_to_bv 64 0) [] [])
               (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model) []
               (bv_and (ms_gpr ms 0) (Z_to_bv 64 255))).
      * exact Hh.
      * exact Hsvc.
      * apply (exit_dispatch_ok (sys_input segs ms x8) model).
        rewrite in_sysno_sys_input. exact Hx8.
      * cbn. reflexivity.
      * apply m_killed_with_halted.
    + intros evs st Hss. exact (sstep_exit_inv ms model x8 evs st Hh Hsvc Hx8 Hss).
    + apply exec_halt.
      * cbn. rewrite m_halted_with_halted. discriminate.
      * unfold exit_post. cbn beta. rewrite app_nil_r, Hgpr. split; [reflexivity |].
        cbn [exits_with cfg_model]. split;
          [ rewrite m_halted_with_halted; reflexivity
          | apply m_killed_with_halted ].
  - (* te_step: one silent instruction *)
    apply (exec_step_only segs _ _ [] (mkCfg ms' model)).
    + apply (sstep_instr segs ms model ms' model); [exact Hh | exact Hsvc |].
      rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
    + intros evs st Hss. exact (sstep_instr_inv ms model ms' evs st Hlazy Hsvc Hstep Hss).
    + eapply exec_conseq; [exact IH |]. intros tr o H. cbn [app]. exact H.
Qed.

(* ========================================================================= *)
(* Trace characterization of an exit-only run — corollaries of [to_exit_exec]. *)
(* ========================================================================= *)

Lemma to_exit_star_only : forall ms model,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  to_exit ms ->
  forall tr c, star segs (mkCfg ms model) tr c ->
    tr = [] \/ tr = [ExitEv (bv_and code (Z_to_bv 64 255)) (Fs.fs_observe (m_fs model))].
Proof.
  intros ms model Hh Hlazy Hte tr c Hstar.
  destruct (exec_realizes _ _ _ (exec_star _ _ _ _ _ (to_exit_exec ms model Hh Hlazy Hte) Hstar))
    as (tr' & o & _ & HQ).
  unfold exit_post in HQ. cbn beta in HQ. destruct HQ as (Heq & _).
  destruct (app_eq_unit _ _ Heq) as [(-> & _) | (-> & _)]; [left | right]; reflexivity.
Qed.

Lemma to_exit_star_admits : forall ms model,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  to_exit ms ->
  exists c, star segs (mkCfg ms model)
              [ExitEv (bv_and code (Z_to_bv 64 255)) (Fs.fs_observe (m_fs model))] c.
Proof.
  intros ms model Hh Hlazy Hte.
  destruct (exec_realizes _ _ _ (to_exit_exec ms model Hh Hlazy Hte))
    as (tr & [c' | c'] & Hm & Heq & Hx); [| destruct Hx].
  subst tr. destruct (mexec_halt_star _ _ _ _ Hm c' eq_refl) as (Hstar & _).
  exists c'. exact Hstar.
Qed.

(* ========================================================================= *)
(* No-error characterization: no reachable config takes the error step.      *)
(* ========================================================================= *)

(** On-path invariant: a reachable config is either still on the straight
    line (model not halted, [to_exit] holds) or already halted. *)
Definition on_path (c : config) : Prop :=
  (m_halted (cfg_model c) = None /\ m_vm_lazy (cfg_model c) = [] /\
   to_exit (cfg_ms c))
  \/ m_halted (cfg_model c) <> None.

Lemma on_path_step : forall c evs c',
  on_path c -> sstep segs c evs (SNext c') -> on_path c'.
Proof.
  intros [ms model] evs [ms' model'] Hop Hss.
  unfold on_path in *; cbn in Hop |- *.
  destruct Hop as [[Hh [Hlazy Hte]] | Hh].
  - destruct Hte as [ms0 x8 Hsvc Hx8 Hgpr | ms0 ms0' Hsvc Hstep Hte].
    + (* te_here *)
      destruct (sstep_exit_inv ms0 model x8 evs (SNext (mkCfg ms' model'))
                  Hh Hsvc Hx8 Hss) as [_ Hc'].
      inversion Hc'; subst. right. cbn. discriminate.
    + (* te_step *)
      destruct (sstep_instr_inv ms0 model ms0' evs (SNext (mkCfg ms' model'))
                  Hlazy Hsvc Hstep Hss) as [_ Hc'].
      inversion Hc'; subst. left. repeat split; assumption.
  - (* already halted: no sstep possible *)
    exfalso. inversion Hss; subst; cbn in Hh; congruence.
Qed.

Lemma on_path_no_error : forall c evs, on_path c -> ~ sstep segs c evs SError.
Proof.
  intros [ms model] evs Hop Hss.
  unfold on_path in *; cbn in Hop.
  destruct Hop as [[Hh [Hlazy Hte]] | Hh].
  - destruct Hte as [ms0 x8 Hsvc Hx8 Hgpr | ms0 ms0' Hsvc Hstep Hte].
    + destruct (sstep_exit_inv ms0 model x8 evs SError Hh Hsvc Hx8 Hss) as [_ Hc'].
      discriminate.
    + destruct (sstep_instr_inv ms0 model ms0' evs SError Hlazy Hsvc Hstep Hss) as [_ Hc'].
      discriminate.
  - inversion Hss; subst; cbn in Hh; congruence.
Qed.

Lemma star_on_path : forall c tr c',
  on_path c -> star segs c tr c' -> on_path c'.
Proof. exact (star_inv segs on_path on_path_step). Qed.

Lemma to_exit_no_error : forall ms model,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  to_exit ms ->
  ~ reaches_error segs (mkCfg ms model).
Proof.
  intros ms model Hh Hlazy Hte. apply exec_no_error.
  eapply exec_conseq; [exact (to_exit_exec ms model Hh Hlazy Hte) |].
  intros tr o (_ & Hx). exact (exits_with_never_errors _ _ _ Hx).
Qed.

End WithSegs.

(* ========================================================================= *)
(* Overlay + enumerate: closing [sim_c] for binaries that read only argc.     *)
(*                                                                           *)
(* The source binary reads argc (the first 8 stack bytes) and branches on *)
(* it.  To let [vm_compute] close [sim_c] for ALL argv, we replace the        *)
(* symbolic stack memory by an "overlay": the first 8 bytes are the concrete  *)
(* little-endian encoding of [argc], every other address defers to an         *)
(* unevaluated base function.  Enumerating argc over its valid range          *)
(* (0..1024, from [valid_argv]) then discharges every case by computation,    *)
(* because the binary only ever reads those 8 concrete bytes.  All lemmas are *)
(* image-INDEPENDENT (generic over segs/init_pc/init_sp/argv/envp).   *)
(*                                                                           *)
(* The address tests are [Z.eqb] over unsigned values:                        *)
(* [bv_unsigned sp + k] cannot wrap in [Z], so the overlay equals the real    *)
(* initial memory for EVERY [sp], including the (unreachable) top-of-address- *)
(* space corner where [sp + k] would wrap under [bv] addition.               *)
(* ========================================================================= *)

Definition overlay_argc_bytes (sp : word) (argc : nat)
    (base_mem : word -> option byte) : word -> option byte :=
  let bytes := word_le8 (nat_to_word argc) in
  fun addr =>
    if (bv_unsigned addr =? bv_unsigned sp)%Z then nth_error bytes 0
    else if (bv_unsigned addr =? bv_unsigned sp + 1)%Z then nth_error bytes 1
    else if (bv_unsigned addr =? bv_unsigned sp + 2)%Z then nth_error bytes 2
    else if (bv_unsigned addr =? bv_unsigned sp + 3)%Z then nth_error bytes 3
    else if (bv_unsigned addr =? bv_unsigned sp + 4)%Z then nth_error bytes 4
    else if (bv_unsigned addr =? bv_unsigned sp + 5)%Z then nth_error bytes 5
    else if (bv_unsigned addr =? bv_unsigned sp + 6)%Z then nth_error bytes 6
    else if (bv_unsigned addr =? bv_unsigned sp + 7)%Z then nth_error bytes 7
    else base_mem addr.

Lemma stm_at (sp : word) (bytes : list byte) (addr : word) (i : nat) :
  (i < length bytes)%nat ->
  bv_unsigned addr = (bv_unsigned sp + Z.of_nat i)%Z ->
  stack_to_mem sp bytes addr = nth_error bytes i.
Proof.
  intros Hi Haddr. unfold stack_to_mem. rewrite Haddr. cbv beta zeta.
  destruct (Z.leb (bv_unsigned sp) (bv_unsigned sp + Z.of_nat i)) eqn:E1.
  2: { apply Z.leb_gt in E1; lia. }
  replace (bv_unsigned sp + Z.of_nat i - bv_unsigned sp)%Z with (Z.of_nat i) by lia.
  destruct (Z.ltb (Z.of_nat i) (Z.of_nat (length bytes))) eqn:E2.
  - rewrite Nat2Z.id. reflexivity.
  - apply Z.ltb_ge in E2. lia.
Qed.

Lemma word_le8_length : forall v, length (word_le8 v) = 8%nat.
Proof. intro v. reflexivity. Qed.

(** The block still OPENS with argc: [create_elf_tables]
    (fs/binfmt_elf.c, Linux v6.18.46, commit             ) writes it at
    the entry stack pointer, below the pointer arrays.  What the new
    layout moved is everything above the auxv, not this word.  The
    image IS the block now, so there is no page tail to see past. *)
Lemma build_stack_starts_with_argc :
  forall inp mbase ph entry (sp : word) draw,
  exists rest,
    entry_stack_image inp mbase ph entry sp draw =
    word_le8 (nat_to_word (length (in_argv inp))) ++ rest.
Proof.
  intros inp mbase ph entry sp draw.
  unfold entry_stack_image, build_stack_bytes, len_word, nat_to_word.
  cbv zeta.
  destruct (string_addrs _ (in_argv inp)) as [? ?].
  destruct (string_addrs _ (in_envp inp)) as [? ?].
  eexists. exact (eq_sym (app_assoc _ _ _)).
Qed.

Lemma build_stack_min_length : forall inp mbase ph entry (sp : word) draw,
  (8 <= length (entry_stack_image inp mbase ph entry sp draw))%nat.
Proof.
  intros inp mbase ph entry sp draw.
  destruct (build_stack_starts_with_argc inp mbase ph entry sp draw)
    as [rest Hr].
  rewrite Hr, length_app, word_le8_length. lia.
Qed.

(** The [i]-th byte of the initial stack memory (i < 8) is the [i]-th byte of
    the little-endian argc.  Goes through this repo's zero-fallback wrapper.
    The address is characterized by its unsigned value (no wrap in [Z]). *)
Lemma init_first8 :
  forall segs init_pc ph init_sp mbase init_rnd inp addr i, (i < 8)%nat ->
  bv_unsigned addr = (bv_unsigned init_sp + Z.of_nat i)%Z ->
  ms_mem (init_machine_state segs init_pc ph init_sp mbase init_rnd inp) addr =
  nth_error (word_le8 (nat_to_word (length (in_argv inp)))) i.
Proof.
  intros segs init_pc ph init_sp mbase init_rnd inp addr i Hi Haddr.
  assert (Hstk : stack_to_mem init_sp
                   (entry_stack_image inp mbase ph
                      (Z_to_bv 64 (Z.of_N init_pc)) init_sp init_rnd) addr
                 = nth_error (word_le8 (nat_to_word (length (in_argv inp)))) i).
  { rewrite (stm_at init_sp _ addr i);
      [ | pose proof (build_stack_min_length inp mbase ph
                        (Z_to_bv 64 (Z.of_N init_pc)) init_sp init_rnd); lia
        | exact Haddr ].
    destruct (build_stack_starts_with_argc inp mbase ph
                (Z_to_bv 64 (Z.of_N init_pc)) init_sp init_rnd) as [rest Hr].
    rewrite Hr. apply nth_error_app1. rewrite word_le8_length. lia. }
  change (ms_mem (init_machine_state segs init_pc ph init_sp mbase init_rnd inp)
            addr)
    with (match stack_to_mem init_sp
                  (entry_stack_image inp mbase ph
                     (Z_to_bv 64 (Z.of_N init_pc)) init_sp init_rnd) addr with
          | Some b => Some b
          | None =>
              if andb (Z.leb (stack_window_lo (in_kernel inp) mbase init_rnd)
                             (bv_unsigned addr))
                      (Z.ltb (bv_unsigned addr) (bv_unsigned init_sp))
              then Some (Z_to_bv 8 0) else None
          end).
  rewrite Hstk.
  destruct (nth_error (word_le8 (nat_to_word (length (in_argv inp)))) i) eqn:E;
    [reflexivity|].
  apply nth_error_None in E. rewrite word_le8_length in E. lia.
Qed.

Lemma actual_mem_is_overlay :
  forall segs init_pc ph init_sp mbase init_rnd inp,
  ms_mem (init_machine_state segs init_pc ph init_sp mbase init_rnd inp) =
  overlay_argc_bytes init_sp (length (in_argv inp))
    (ms_mem (init_machine_state segs init_pc ph init_sp mbase init_rnd inp)).
Proof.
  intros segs init_pc ph init_sp mbase init_rnd inp.
  apply functional_extensionality. intro addr.
  unfold overlay_argc_bytes.
  destruct ((bv_unsigned addr =? bv_unsigned init_sp)%Z) eqn:E0;
    [ apply Z.eqb_eq in E0;
      apply (init_first8 segs init_pc ph init_sp mbase init_rnd inp addr 0); lia | ].
  destruct ((bv_unsigned addr =? bv_unsigned init_sp + 1)%Z) eqn:E1;
    [ apply Z.eqb_eq in E1;
      apply (init_first8 segs init_pc ph init_sp mbase init_rnd inp addr 1); lia | ].
  destruct ((bv_unsigned addr =? bv_unsigned init_sp + 2)%Z) eqn:E2;
    [ apply Z.eqb_eq in E2;
      apply (init_first8 segs init_pc ph init_sp mbase init_rnd inp addr 2); lia | ].
  destruct ((bv_unsigned addr =? bv_unsigned init_sp + 3)%Z) eqn:E3;
    [ apply Z.eqb_eq in E3;
      apply (init_first8 segs init_pc ph init_sp mbase init_rnd inp addr 3); lia | ].
  destruct ((bv_unsigned addr =? bv_unsigned init_sp + 4)%Z) eqn:E4;
    [ apply Z.eqb_eq in E4;
      apply (init_first8 segs init_pc ph init_sp mbase init_rnd inp addr 4); lia | ].
  destruct ((bv_unsigned addr =? bv_unsigned init_sp + 5)%Z) eqn:E5;
    [ apply Z.eqb_eq in E5;
      apply (init_first8 segs init_pc ph init_sp mbase init_rnd inp addr 5); lia | ].
  destruct ((bv_unsigned addr =? bv_unsigned init_sp + 6)%Z) eqn:E6;
    [ apply Z.eqb_eq in E6;
      apply (init_first8 segs init_pc ph init_sp mbase init_rnd inp addr 6); lia | ].
  destruct ((bv_unsigned addr =? bv_unsigned init_sp + 7)%Z) eqn:E7;
    [ apply Z.eqb_eq in E7;
      apply (init_first8 segs init_pc ph init_sp mbase init_rnd inp addr 7); lia | ].
  reflexivity.
Qed.

Lemma machine_state_eta : forall ms : machine_state,
  ms = {| ms_regs := ms_regs ms; ms_fregs := ms_fregs ms; ms_pc_val := ms_pc_val ms;
          ms_svc_pending := ms_svc_pending ms; ms_resv := ms_resv ms; ms_fcsr := ms_fcsr ms;
          ms_mem := ms_mem ms; ms_rom := ms_rom ms |}.
Proof. intros []; reflexivity. Qed.

(** The "enumeration state": structural fields from the initial state
    (none of them reads argv), [ms_mem] replaced by an overlay with a
    FREE [argc]/base.  It takes the launch's own [inp] and mmap base
    rather than building a [State.ProcInput] of its own: the entry
    image is a function of the whole input now, so there is no
    argv-free instance of it to name. *)
Definition enum_state (segs : list Segment) (init_pc : N) (ph : PhdrInfo)
    (init_sp mbase : word) (init_rnd : EntryDraw) (inp : ProcInput)
    (argc : nat) (base : word -> option byte) : machine_state :=
  {| ms_regs       := ms_regs (init_machine_state segs init_pc ph init_sp mbase init_rnd inp);
     ms_fregs      := ms_fregs (init_machine_state segs init_pc ph init_sp mbase init_rnd inp);
     ms_pc_val     := ms_pc_val (init_machine_state segs init_pc ph init_sp mbase init_rnd inp);
     ms_svc_pending := ms_svc_pending (init_machine_state segs init_pc ph init_sp mbase init_rnd inp);
     ms_resv       := ms_resv (init_machine_state segs init_pc ph init_sp mbase init_rnd inp);
     ms_fcsr       := ms_fcsr (init_machine_state segs init_pc ph init_sp mbase init_rnd inp);
     ms_mem        := overlay_argc_bytes init_sp argc base;
     ms_rom        := ms_rom (init_machine_state segs init_pc ph init_sp mbase init_rnd inp) |}.

(** Bridge: the real initial state equals the enumeration state at
    [argc := length argv] and [base := its own memory]. *)
Lemma init_eq_enum_state :
  forall segs init_pc ph init_sp mbase init_rnd inp,
  init_machine_state segs init_pc ph init_sp mbase init_rnd inp =
  enum_state segs init_pc ph init_sp mbase init_rnd inp
    (length (in_argv inp))
    (ms_mem (init_machine_state segs init_pc ph init_sp mbase init_rnd inp)).
Proof.
  intros segs init_pc ph init_sp mbase init_rnd inp. unfold enum_state.
  rewrite (machine_state_eta
             (init_machine_state segs init_pc ph init_sp mbase init_rnd inp)) at 1.
  f_equal; try reflexivity. apply actual_mem_is_overlay.
Qed.

(* ========================================================================= *)
(* Run-level packaging: the two facts, and the equivalence glue.              *)
(* ========================================================================= *)

(** The run-level omni judgment of an exit-only binary. *)
Lemma exit_omni_run : forall segs pc ph sp brk0 mb rnd lim code inp F,
  sim_c (run_segments segs inp sp mb) code F (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) = true ->
  omni_run (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp
    (exit_post code (in_fs inp)).
Proof.
  intros segs pc ph sp brk0 mb rnd lim code inp F Hsim.
  cbn [omni_run]. unfold init_config.
  exact (to_exit_exec (run_segments segs inp sp mb) code
           (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp)
           (with_vdso (vdso_run_init (ed_vdso rnd))
              (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp))
           eq_refl eq_refl (sim_c_to_exit (run_segments segs inp sp mb) code F _ Hsim)).
Qed.

Lemma exit_obs_iff : forall segs pc ph sp brk0 mb rnd lim code inp F,
  sim_c (run_segments segs inp sp mb) code F (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) = true ->
  forall tr, obs_trace (run_segments segs inp sp mb) (init_config (run_segments segs inp sp mb) pc ph sp brk0 mb rnd lim inp) tr
             <-> is_prefix tr [ExitEv (bv_and code (Z_to_bv 64 255)) (Fs.fs_observe (in_fs inp))].
Proof.
  intros segs pc ph sp brk0 mb rnd lim code inp F Hsim tr.
  apply exec_obs_iff.
  eapply exec_conseq; [exact (exit_omni_run segs pc ph sp brk0 mb rnd lim code inp F Hsim) |].
  intros tr' o (Heq & Hx). split; [exact Heq | exact (exits_with_never_errors _ _ _ Hx)].
Qed.

Lemma exit_no_error_run : forall segs pc ph sp brk0 mb rnd lim code inp F,
  sim_c (run_segments segs inp sp mb) code F (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) = true ->
  ~ reaches_error (run_segments segs inp sp mb) (init_config (run_segments segs inp sp mb) pc ph sp brk0 mb rnd lim inp).
Proof.
  intros segs pc ph sp brk0 mb rnd lim code inp F Hsim. apply exec_no_error.
  eapply exec_conseq; [exact (exit_omni_run segs pc ph sp brk0 mb rnd lim code inp F Hsim) |].
  intros tr o (_ & Hx). exact (exits_with_never_errors _ _ _ Hx).
Qed.

(** The code half of [exit_post], consumed and pinned: the run satisfies
    [MustExit.must_exit_with] at the masked code, and at no other. *)
Lemma exit_must_exit_with : forall segs pc ph sp brk0 mb rnd lim code inp F,
  sim_c (run_segments segs inp sp mb) code F (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) = true ->
  must_exit_with (bv_and code (Z_to_bv 64 255)) (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp.
Proof.
  intros segs pc ph sp brk0 mb rnd lim code inp F Hsim. apply must_exit_with_iff.
  eapply exec_conseq; [exact (exit_omni_run segs pc ph sp brk0 mb rnd lim code inp F Hsim) |].
  intros tr o (_ & Hx). exact Hx.
Qed.

Lemma exit_omni_run_code_unique : forall segs pc ph sp brk0 mb rnd lim code inp F code',
  sim_c (run_segments segs inp sp mb) code F (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) = true ->
  omni_run (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp (exits_with code') ->
  code' = bv_and code (Z_to_bv 64 255).
Proof.
  intros segs pc ph sp brk0 mb rnd lim code inp F code' Hsim Hex.
  pose proof (exit_omni_run segs pc ph sp brk0 mb rnd lim code inp F Hsim) as Hrun.
  cbn [omni_run] in Hrun, Hex.
  destruct (exec_realizes _ _ _ Hrun) as (tr & [c' | c'] & Hm & _ & Hx); [| destruct Hx].
  pose proof (exec_sound _ _ _ Hex _ _ Hm) as Hx'.
  cbn [exits_with] in Hx, Hx'. destruct Hx as (Hx & _). destruct Hx' as (Hx' & _).
  rewrite Hx in Hx'. injection Hx' as Hx'. symmetry. exact Hx'.
Qed.

(** The omni equivalence for two exit-only binaries reaching the same
    exit code, at the two role budgets.  Trace agreement is the two
    [exit_obs_iff] instances under [OmniEquivalence.trace_equiv_iff_omni]
    (both runs have the same exact trace); the source's coverage and the
    target's error-freedom are [exit_omni_run] weakened. *)
Lemma exit_omni_strong_equiv :
  forall source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd code inp FR FA,
  sim_c (run_segments source_segs inp rsp rmb) code FR
    (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp) = true ->
  sim_c (run_segments target_segs inp asp amb) code FA
    (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp) = true ->
  omni_strong_equiv (mkImage source_segs rpc rph) (mkImage target_segs apc aph)
                    (mkEntry rsp rbrk rmb rrnd) (mkEntry asp abrk amb arnd) inp.
Proof.
  intros source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd code inp FR FA
    Hsource Htarget.
  split.
  { cbn [image_run_segments img_segments en_sp en_mmap_base].
    eapply coexec_conseq;
      [apply exec_coexec;
       exact (exit_omni_run source_segs rpc rph rsp rbrk rmb rrnd source_alloc_limit code inp FR Hsource) |].
    intros tr o (_ & Hx).
    exact (never_errors_covered _ _ _ (exits_with_never_errors _ _ _ Hx)). }
  right. split.
  - apply trace_equiv_iff_omni. intro tr. cbn.
    rewrite (exit_obs_iff source_segs rpc rph rsp rbrk rmb rrnd source_alloc_limit code inp FR Hsource tr).
    rewrite (exit_obs_iff target_segs apc aph asp abrk amb arnd target_alloc_limit code inp FA Htarget tr).
    reflexivity.
  - apply bh_errors_iff. cbn.
    apply (exit_no_error_run target_segs apc aph asp abrk amb arnd target_alloc_limit code inp FA Htarget).
Qed.

(** The [Equivalence]-level equivalence for two exit-only binaries reaching
    the same exit code. *)
Lemma exit_strong_equiv :
  forall source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim code inp FR FA,
  sim_c (run_segments source_segs inp rsp rmb) code FR
    (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp) = true ->
  sim_c (run_segments target_segs inp asp amb) code FA
    (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp) = true ->
  Equivalence.modeled (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
  /\ Equivalence.equiv (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
                       (run (mkImage target_segs apc aph) alim (mkEntry asp abrk amb arnd) inp).
Proof.
  intros source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim code inp FR FA
    Hsource Htarget.
  split.
  { apply no_error_run_modeled.
    apply (exit_no_error_run source_segs rpc rph rsp rbrk rmb rrnd rlim code inp FR Hsource). }
  right. split.
  - intro tr. cbn.
    rewrite (exit_obs_iff source_segs rpc rph rsp rbrk rmb rrnd rlim code inp FR Hsource tr).
    rewrite (exit_obs_iff target_segs apc aph asp abrk amb arnd alim code inp FA Htarget tr).
    reflexivity.
  - cbn. apply (exit_no_error_run target_segs apc aph asp abrk amb arnd alim code inp FA Htarget).
Qed.
