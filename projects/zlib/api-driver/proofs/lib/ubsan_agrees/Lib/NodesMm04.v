(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import PropExec MState ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import MmapComplete.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.FO.P04 Require Import Mmap Mprotect.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import OldShims.                   
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_NodesMm04 () := KReplay.lz_vm "##zRI4ELinuxProcessSemantics?!s<25State5Model00I47Corelib4Init5Logic2eq!s@49Datatypes4bool00C6!t>I3Sys2Mm4Mmap>mmap_modeled_bC45stdpp9bitvector;definitions7Z_to_bvK!tW+7Numbers7BinNums1N02!sD=8positive!sKI3!t6>Z01K!v,A1C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees2FO3P04!v9$D!v9$grant_refusable!tCB2!wJW@place_declin!wL%!yOO8m_kernel!s]TvmmapsC56Stdlib6ZArith6BinInt1Z2le!sB<3add!w#W3Lib9NodesMm043LMmBtask_unmapped_base!u?Smap_top!t^e8Anon!{}$anon_len_facts!}J83and00C5!x_M7Syscall5w_is!~,-!{D60!uzQ?page_round_up_Z!}~A;bv_unsigned!#3u9x00!#4mP=!uR&Effect!u6Opecs<s!sd%_specK!saKMonad7outcome!~o?list01!#76Qeven!u?N3Run9!#3-$l!}yS7eff_retC!u8;3orbC4!}B&4Bool!s'$=orb_false_iff!sd<4negb!#4HVH!|i$noreserve_backed_ok!#6Zb@vm_gap_available!uS6>neg!uT/!~<m@!~<$!#8$$placeI!|=@2bv00!#5CfPl>linux!tC%_is!y<Q6kb_thp!s[Q9alloc!#5uqE!y-$errnos_not_small!yxK6Checks3Sys7Prelude<!sr$_ret_in!zhW;!t`-K!#5%:1K!#5%^1!#B^<prod!#B~>list00!#4NA2K!t-A!#4nQ7MemCopy!tf>3nat!#DeXAwith_!w:$backing!zTQ;!sf$!#?f$!w[Q6VmMaps01!t?Rvm_!#4t%d!#7BQvm_maps!t>Unoacces!s`R<vm_start_brk!#3#Qvm!s[U8vm_limit!tuU!xn&!#C7R:vm_init_spK!#B7;!{TR<!}b&Input00I!#49]check_result!#CfL!sp&?ExecutableSpecs=!st%!#@m%K!tek1!tebD!te0_ok!#>~5!wS%8eq_ind_rC7!u2T!#34&:!t<%mma!#:[Q6in_argC9!#:XX5Nodes:pure_input!#P_?!#QJG1!si@3K!#6i?1!sEA2!#</]>!y5't_only!#>bQ!#<l'!weREINVAL!#=F\anon_b!#:>;6option!#KQR7FdEntry!#M[R9fd_looku!zdR5m_fds!#OoV4fd32!~sl3!u,REBADF!#><W!x'$plain!x1&!u:l2!#L3<andb!#5MQ9Placement!#HG2!t~]:listNN_eq!#MiW?!#Mi%!#>Y$_!sjX!#HM$fixed!sp/!#ZJ;le!#QFQ:two_pow_64!#8E]I!#8E+!t{&overflow!ty=eq!u>=6modulo!~3Rpage_siz!#]b=lt!v>R;region_fre!#A2Q<map_contains!#UE<app!ys]!w2%rw!#W+<5Riscv!{8'6bv!{4[G!t?2udget_ok!{<X!#Jr+rep!}o'!spWB!td1nex!smXL!sm1span!uXaG!sw6!tk[I!#3N%!vI&!#3XaC!st2rw_b!#SM9q01!#BnZ!#VH+B!#6C+_refl_fo!#WEm?anon_of!#o>&!yZ]off_alig!#k]$!tpm;!tp&f!y`N!#6`,?DispatchComputeB!#IE0mma!#[4nCia!#og%l!#YX$_in!#a7bF!~F&!#b6$!#pm'!#`ssof!#T5+!{~W!#4B+destroy!ydYI!~X-!so+!~Z%!#95O=maps_subtrac!#3>WM!#>z6!#48'".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(*                port727 (          , TRIAL):         's own mmap placement, beside FO/P04's local Mmap. *)
Module LMm := LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.
Module LPl := LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.

(*                port727 (OPTION 4,                 ;                                         ): FO/P04's
   first-fit base is a Linux placement (Checks/Placement.v l.867 linux_place_exists) once the top-down window
   reaches [task_unmapped_base + nZ]: a base below task_unmapped_base then ends below mmap_top, and any other base
   lies in the fallback window [task_unmapped_base, alloc_top). Every reachable state meets the premise
   (mmap_top >= min (mmap_base_min, alloc_top), both far above task_unmapped_base = 0x2aaaaab000). *)
Lemma p04_gap_linux_place : forall h thp hint nZ,
  0 < nZ -> nZ mod page_size = 0 ->
  LMm.task_unmapped_base + nZ <= mmap_top h ->
  Mmap.vm_gap_available h nZ = true ->
  exists a, LMm.linux_place h thp hint nZ a.
Proof.
  intros h thp hint nZ Hn Hal Htop Hg.
  destruct (Mmap.vm_gap_available_find _ _ Hg) as [a Ha].
  destruct (Mmap.vm_find_base_sound _ _ _ Ha) as (A1 & A2 & A3 & A4).
  apply LPl.linux_place_exists; [exact Hn | exact Hal |].
  exists (bv_unsigned a).
  assert (Ea : Z_to_bv 64 (bv_unsigned a) = a) by apply Z_to_bv_bv_unsigned.
  assert (Hps : page_size <= bv_unsigned a).
  { change page_size with 4096 in *. pose proof (Z_div_mod_eq_full (bv_unsigned a) 4096). lia. }
  destruct (Z_lt_ge_dec (bv_unsigned a) LMm.task_unmapped_base) as [Hlt|Hge].
  - left. unfold LMm.gap_fits. rewrite Ea. split; [exact A1|]. split; [exact Hps|]. split; [lia| exact A4].
  - right. unfold LMm.gap_fits. rewrite Ea. split; [exact A1|]. split; [lia|]. split; [exact A3| exact A4].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma errno_of_None_not_errno : forall r es, errno_of r = None -> errno_ret_in es r = true ->
  errnos_ok es = true -> False.
Proof.
  intros r es Hn Hin Hok. apply errno_ret_in_true in Hin as (e & HIn & ->).
  pose proof (errnos_ok_range es e Hok HIn) as [H1 H2].
  rewrite errno_of_errno_ret in Hn by lia. discriminate.
Qed.

Lemma errno_ret_in_nil : forall r, errno_ret_in [] r = false.
Proof. reflexivity. Qed.

Lemma mmap_errnos_when_false : mmap_errnos_when false = [].
Proof. reflexivity. Qed.

Lemma mmap_destructive_errnos_nil : mmap_destructive_errnos = [].
Proof. reflexivity. Qed.

(* [comment removed for export] *)
Lemma errno_ret_in_when : forall b r, errno_ret_in (mmap_errnos_when b) r = true -> b = true /\ r = errno_ret ENOMEM.
Proof.
  intros [|] r H; [|rewrite mmap_errnos_when_false, errno_ret_in_nil in H; discriminate].
  split; [reflexivity|]. apply errno_ret_in_true in H as (e & HIn & ->). destruct HIn as [<-|[]]. reflexivity.
Qed.

Lemma errno_ret_in_mprotect_when : forall b r,
  errno_ret_in (mprotect_errnos_when b) r = true -> b = true /\ r = errno_ret ENOMEM.
Proof.
  intros [|] r H; [|cbn in H; discriminate].
  split; [reflexivity|]. apply errno_ret_in_true in H as (e & HIn & ->). destruct HIn as [<-|[]]. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma errno_of_below_top : forall r h nZ, 0 <= nZ -> bv_unsigned r + nZ <= alloc_top h -> errno_of r = None.
Proof.
  intros r h nZ Hn Hb. pose proof (alloc_top_room h) as R. unfold two_pow_64, stack_max_size in R.
  apply errno_of_small. lia.
Qed.

(* [comment removed for export] *)
Lemma bv_eqb_errno_small : forall e (aw : word), errno_of aw = None -> 1 <= e <= 4095 ->
  bv_eqb (errno_ret e) aw = false.
Proof.
  intros e aw Hn He. destruct (bv_eqb (errno_ret e) aw) eqn:E; [|reflexivity].
  apply bv_eqb_eq in E. rewrite <- E, errno_of_errno_ret in Hn by lia. discriminate.
Qed.

Lemma page_round_up_Z_nonneg' : forall z, 0 <= z -> 0 <= page_round_up_Z z.
Proof. intros z Hz. unfold page_round_up_Z, page_size. apply Z.mul_nonneg_nonneg; [apply Z.div_pos; lia|lia]. Qed.

Lemma page_size_4096 : page_size = 4096.
Proof. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma gap_available_of_free_base : forall h nZ g,
  0 <= nZ -> g mod 4096 = 0 -> 0 < g -> g + nZ <= alloc_top h ->
  region_free (vm_reserved h ++ vm_maps h) (Z_to_bv 64 g) (Z_to_bv 64 nZ) = true ->
  Mmap.vm_gap_available h nZ = true.
Proof.
  intros h nZ g Hn Hal Hpos Htop Hfree. pose proof (alloc_top_lt h) as T. unfold two_pow_64 in T.
  assert (Hg : bv_unsigned (Z_to_bv 64 g) = g) by (apply unsigned_lit; lia).
  apply (MmapComplete.vm_gap_available_complete h nZ (Z_to_bv 64 g)); rewrite ?Hg; assumption.
Qed.

Lemma grant_refusable_false_intro : forall flags m nZ,
  mmap_noreserve_b flags = false ->
  vm_backing_used m + nZ <= vm_limit (m_vmmaps m) ->
  Mmap.vm_gap_available (m_vmmaps m) nZ = true ->
  Mmap.mmap_grant_refusable flags m nZ = false.
Proof.
  intros flags m nZ Hnr Hb Hg. unfold Mmap.mmap_grant_refusable, mmap_noreserve_backed_ok.
  rewrite Hnr, Hg. rewrite (proj2 (Z.leb_le _ _) Hb). reflexivity.
Qed.

Lemma reserve_refusable_false_intro : forall m nZ,
  Mmap.vm_gap_available (m_vmmaps m) nZ = true -> Mmap.mmap_reserve_refusable m nZ = false.
Proof. intros m nZ Hg. unfold Mmap.mmap_reserve_refusable. rewrite Hg. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(** Forced-only port: a refusal outcome of an allocation node, beside a non-refusal outcome of the same
    input, is not a node step — the node relation removes it as a spurious refusal.  This is the one fact
    the patch-04 proofs read off the patched errno lists ([mmap_errnos_when] of a [*_refusable] test); each
    arm below supplies the non-refusal outcome (the GRANT) when its [*_refusable] test is false. *)
Lemma listNN_eqb_refl_fo : forall l, listNN_eqb l l = true.
Proof. intros l. apply listNN_eqb_eq. reflexivity. Qed.

Lemma nstep_refusal_no_grant : forall n i mo eff mo' evs eff2 mo2 evs2,
  node_input n = Some i -> nstep n mo eff mo' evs ->
  injected_family_off alloc_forced_cfg i = true ->
  refusal_b i mo (eff_ret eff) = true ->
  syscall_spec i mo (LinuxProcessSemantics.LinuxProcessSem.Monad.Ok eff2 mo2 evs2) -> refusal_b i mo (eff_ret eff2) = false -> False.
Proof.
  intros n i mo eff mo' evs eff2 mo2 evs2 Hi Hst Hoff Hr Hs2 Hnr2.
  destruct n; cbn [node_input] in Hi; try discriminate; injection Hi as <-; cbn [nstep node_input] in Hst;
    first [ destruct Hst as (_ & _ & _ & Hns) | destruct Hst as (_ & _ & Hns) ];
    apply Hns; (split; [exact Hoff|]); (split; [exact Hr|]); exists eff2, mo2, evs2; split; assumption.
Qed.

(*        mm1: the forward half of the #2049 nstep_mmap_iff (Lib/Nodes), which needs no noreserve premise: that
   premise serves the backward half only. *)
Lemma nstep_mmap_fwd04 : forall addr len prot flags mo eff mo' evs,
  nstep (NMmap addr len prot flags) mo eff mo' evs ->
  check_mmap (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
             (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff mo = CheckOk mo' evs
  /\ ~ spurious_refusal_cfg alloc_forced_cfg
         (pure_input 222 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags;
                          Z_to_bv 64 (-1); Z_to_bv 64 0]) mo eff.
Proof.
  intros until evs. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_mmap. tauto.
Qed.

Section AnonMmap.
Variables (addr len prot flags : Z).
Hypothesis Hlen : 0 < len < 2^64.

Let lenw := Z_to_bv 64 len.
Let nZ := mmap_len len.
Let ia := pure_input 222 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags;
                          Z_to_bv 64 (-1); Z_to_bv 64 0].

Lemma anon_len_facts : w_is0 lenw = false /\ page_round_up_Z (bv_unsigned lenw) = nZ.
Proof.
  split.
  - subst lenw. rewrite w_is0_lit by lia. apply Z.eqb_neq. lia.
  - subst lenw nZ. rewrite unsigned_lit by lia. reflexivity.
Qed.

Lemma anon_off_ok : negb (mmap_off_aligned_b (Z_to_bv 64 0)) = false.
Proof. reflexivity. Qed.

Lemma anon_of_modeled :
  mmap_modeled_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true ->
  negb (mmap_anon_b (Z_to_bv 64 flags)) = false.
Proof.
  intros Hshape.
  unfold mmap_modeled_b in Hshape. apply andb_prop in Hshape as [Hs _]. apply andb_prop in Hs as [_ Hs].
  unfold mmap_anon_b. apply Z.eqb_eq in Hs. unfold mmap_flags_core in Hs.
  apply negb_false_iff. apply negb_true_iff. apply Z.eqb_neq. intros Z0.
  assert (T : Z.testbit (Z.ldiff (bv_unsigned (Z_to_bv 64 flags)) MAP_NORESERVE) 5 = true) by (rewrite Hs; reflexivity).
  rewrite Z.ldiff_spec in T. apply andb_prop in T as [T _].
  assert (T' : Z.testbit (Z.land (bv_unsigned (Z_to_bv 64 flags)) MAP_ANONYMOUS) 5 = true) by (rewrite Z.land_spec, T; reflexivity).
  rewrite Z0 in T'. discriminate.
Qed.

Lemma anon_of_noaccess :
  mmap_noaccess_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true ->
  negb (mmap_anon_b (Z_to_bv 64 flags)) = false
  /\ mmap_modeled_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = false.
Proof.
  intros Hshape.
  assert (Hs0 := Hshape). unfold mmap_noaccess_b in Hs0. apply andb_prop in Hs0 as [Hs0 _]. apply andb_prop in Hs0 as [Hp Hf].
  split.
  - unfold mmap_anon_b. apply Z.eqb_eq in Hf. unfold mmap_flags_core in Hf.
    apply negb_false_iff. apply negb_true_iff. apply Z.eqb_neq. intros Z0.
    assert (T : Z.testbit (Z.ldiff (bv_unsigned (Z_to_bv 64 flags)) MAP_NORESERVE) 5 = true) by (rewrite Hf; reflexivity).
    rewrite Z.ldiff_spec in T. apply andb_prop in T as [T _].
    assert (T' : Z.testbit (Z.land (bv_unsigned (Z_to_bv 64 flags)) MAP_ANONYMOUS) 5 = true) by (rewrite Z.land_spec, T; reflexivity).
    rewrite Z0 in T'. discriminate.
  - unfold mmap_modeled_b. apply Z.eqb_eq in Hp. rewrite Hp. reflexivity.
Qed.

Lemma ia_off : injected_family_off alloc_forced_cfg ia = true.
Proof. reflexivity. Qed.

Lemma ia_refusal_enomem : forall mo, refusal_b ia mo (errno_ret ENOMEM) = true.
Proof. intros mo. reflexivity. Qed.

Lemma ia_refusal_errno_in : forall mo r, refusal_b ia mo r = errno_ret_in mmap_errnos r.
Proof. intros mo r. reflexivity. Qed.

Lemma mmap_errnos_not_small : forall r h, bv_unsigned r + nZ <= alloc_top h -> errno_ret_in mmap_errnos r = false.
Proof.
  intros r h Hb. pose proof (mmap_len_bound len ltac:(lia)) as LB. fold nZ in LB.
  assert (NOERR : errno_of r = None) by (apply (errno_of_below_top r h nZ); [lia | exact Hb]).
  unfold errno_ret_in, mmap_errnos. cbn [existsb]. rewrite bv_eqb_sym.
  rewrite (bv_eqb_errno_small ENOMEM r NOERR) by (unfold ENOMEM; lia). reflexivity.
Qed.

(*                port727: at 727298f3 the anonymous grant is Linux's placement ([linux_place_is], Checks/Sys/Mm/
   Mmap.v l.111) behind the hinted decline ([place_declined_b], #146). Two premises are ADDED (statement change):
   the decline premise (the ruled hint = 0 / no-decline form; a NULL hint discharges it by place_declined_b_null)
   and OPTION 4's window premise (                ). The P04 refusability premise stays and gives the base. *)
Lemma anon_grant_place : forall mo,
  Mmap.vm_gap_available (m_vmmaps mo) nZ = true ->
  LMm.task_unmapped_base + nZ <= mmap_top (m_vmmaps mo) ->
  exists a, LPl.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) (Z_to_bv 64 addr) nZ a = true
            /\ bv_unsigned a + nZ <= alloc_top (m_vmmaps mo).
Proof.
  intros mo Rg Htop.
  pose proof (mmap_len_bound len ltac:(lia)) as LB. fold nZ in LB.
  assert (HnAl : nZ mod page_size = 0) by (subst nZ; unfold mmap_len; apply LPl.page_round_up_Z_aligned).
  assert (HnPos : 0 < nZ) by lia.
  destruct (p04_gap_linux_place (m_vmmaps mo) (kb_thp (m_kernel mo)) (Z_to_bv 64 addr) nZ HnPos HnAl Htop Rg)
    as [p Hp].
  destruct (LPl.linux_place_admissible _ _ _ _ _ HnPos HnAl Hp) as (B1 & B2 & B3 & B4).
  pose proof (alloc_top_room (m_vmmaps mo)) as Hroom.
  assert (Up : bv_unsigned (Z_to_bv 64 p) = p) by (apply unsigned_lit; unfold stack_max_size, two_pow_64 in *; lia).
  exists (Z_to_bv 64 p). split.
  - apply LPl.linux_place_is_iff; [exact HnPos| exact HnAl| rewrite Up; exact Hp].
  - rewrite Up. exact B3.
Qed.

(** GRANT, anonymous rw arm: with budget and a free range, the spec admits a grant. *)
Lemma mmap_anon_rw_grant : forall mo,
  mmap_modeled_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true ->
  Mmap.mmap_grant_refusable (Z_to_bv 64 flags) mo nZ = false ->
  place_declined_b (m_kernel mo) (m_vmmaps mo) (Z_to_bv 64 addr) nZ = false ->
  LMm.task_unmapped_base + nZ <= mmap_top (m_vmmaps mo) ->
  exists eff2 mo2, syscall_spec ia mo (LinuxProcessSemantics.LinuxProcessSem.Monad.Ok eff2 mo2 []) /\ refusal_b ia mo (eff_ret eff2) = false.
Proof.
  ltac2:(KReplay.run1z (kr_t_NodesMm04 ()) [] "#$@9p%1p%2p%3p'2g0000S10g000fS11g001@S12g001`g002cS13g003IS14g003gS15Q!s%1g004LS16O1O1O1S17!s/%O1S18p,4protO2S19Q13Q18p,5flagsO2S1:!s9%g0051S1;O2S1<O3S1=g005OS1>O3Q11Q!t]$5oQ1:f1p,2nZO3g007DS1?!sG-7dS1@g008iS1Af2O1g009`S1Bf2O1!tJ'4addrO2S1C!so%4Q1?!st$:WS1Dg00;3S1Eg00;P!sG%2g00<iQ1Bf3!uK$2g00=`g00?:S1F!tK+?US1Gp,4lenwO1!s{$S1HQ!vo$@OS1Ig00@mS1Jg00AkS1K!t\%!sU$2O1S1L!uO&S1MO2Q1FQ1HQ1Mg00BUS1Ng00BoS1OQ1OQ1NQ10!s%$Fg00CmS1Pp,2iaf8g00DhS1QQ1Of1f0g00E`S1Rg00F@S1SO1O4S1T!vQ-G6S1U!sc,GlS1Vf1O1O3!u8$O2i203mo2pB0120O2i214eff!s6%1O2f0!tu%Q12!s%$!v-,HbS1Wf1f0O2!sq$!sB+f!s6%S1X!s6&!vK'YO2pB1!zL$Z!sT$Y!sG&0!sG&[O2!s8%Q1Wf2f1!t$&S1\!s^%Q1\!t4,!u7%Q1X!s|'g00I?!t_%f1n20010!s#$12!s-%0i222b!uP%2i232b1!s2$3!uR'ZpB1122!s+$3!v{$I`S1]g00J>S1^Q1:f:!x2&O1S1_Q!sB$KKS1`Q1Bf:O!zy&!x\$af8!v2-Q1_Q!{1,Q1a!wD&!sG-]Q!t1%;!t1+!sX0]Q!t4%;!t4-!sG&NQ!yM4Q!yH'>Q!x},Q!xx'>Q!xs2!xl'!xd/!td1=!tdA>!td5!uR0f0!s_0f1Q1>O3!x|'b!xv,>!t&-f1!|v+c!xo'c!yz,!sg+g00L\f0O1!xe;41b!uP$4S1d!t%$b!xR$4S1ef0!uW&@!}T+ff2!zF,f!ta&dQ!sR%!ud$B!ud+S1gf3!sT,g!sT$g00M>fCf0f!we%g00NZS1hQ18O1S1iQ1i!|W/O=S1jQ1BfDO1g00PRS1kQ1AfDO!uv$!#4u$f0O5!tY&DQ1EQ1KQ18f0O2!tW+lg00QGS1m!sq&O1O2O2i251a!us$5O2!y8$!tM0Q!tH%EO1Q!tC%E!tC=lQ!t&%E!t&'!s}%!z>AG!z>7G!z>G!ts4G!ts+G!tsEG!ts'!sl3H!sl+H!sl01!v~71!v~+!s}&!sZ$!vg&!uj<K!uj7K!}&M!tv$J!tv+J!tv03!tv74!tv3K!#:h'R?f5Q1BfLO1f0O!#8g+S`S1ng00ThS1of5!#6i%g00UhS1p!uT>O!uT7O!uTAg00VBS1qf6Q1Rg00W@S1rQ1ig00W`S1sQ1hQ14Q!#?>'2O1S1tg00X@S1uQ!sR$Q1iO2S1vg00X`S1w!s9%f6!#>6&!{m&xO4S1yQ1RQ1vO1S1zO3Q1z!tE%Y@S1{O1!sC$!tM&Z8!t;%|O6S1}Q1p!ug5NQ1Q!v'$qf7Q1tQ1uQ1vQ!tO+7Q!tB%~Q1zO3S20!t=%Q!t8%|O6S21f0!s8$SO1O4!vZ4NQ1VQ2!v[5g00ZWS22Q1:f6Q1xg00[]S23g00\WS24g00]NS2!xL$M!y:%!th%yg00^HS26!s@+!xG$_>S27!s9+g00`8S28!s7/a3S29!s70hS2:!s7/b_S2;!s7/cZS2<!t6,8fMO2O4S2=g00dS!vb+M!vb'}Q2=!v&>MQ1VQ1}O1S2>O3S2?!zT'dnS2@!sh$!we%s!sh$!~;%g00ekS2Ag00g5S2Bf4f3f2!s]$hBS2C!#>R$O3Q1Pf5f3!tY%f4f2f!tQ$!#9|%2DQ1Pf4f2!sF&3!s]$!tq&2AQ2Bf5f4f3O3Q2C!#@+$O3S2E!#:8%2EQ1Pf6f4!se&5!tR$4!#:B,iL!tg%!s~$5!#:J:63evs!xo$6i272m'!s2$7i281m!s1$8i293eff!s3$9i2:1i!s1$:Q!v?72DpB1126!s+$7!s+$8!s+$9!s+$:f0!w?$Q21fNQ!z&%7Q1xQ23Q24Q!ys%NO1O1S2F!yv'~Q!yq%!s>&GO3Q!yo%!s7&HQ!ym%!s5&IQ!yk%!s5&JQ!yi%!s5&KQ!yg%!s5&LQ!ye%!s5&MO8fN!yh%N!yM'g00j`S2OQ!x`$k>S2Pg00lDS2Qg00m9g00nB!#K{$n`S2RQ!s%+15!s+$!#L5%!s$,S2S!uR$iQ1C!s/'!#3[$3lenO2S2T!s='9!s/':!sO/g00oE!t#%2S2U!sA'<!u%$iO1O3!s$-2S2Vg00ocS2WO2Q2QQ2Vg010BS2XQ2WO1!s;'Q2XQ!s9'1S2Y!s>0YO1S2Z!s90ZO1S2[!s90[!st%1fNO8S2\Q2A!{4%f0Q2C!x^&8!x^3O!t>%]!#5@28!#5@$2^!xn&!sN&_!xn+!s7&`!xn&!s5&a!xn&!s5&b!xn&!s5&c!xn&!s5&d!xn&!s5&eO8fOO2O4!#3:'2S2fO3i2;1c!{]$;Q2OQ12Q1?!s+$!}a$12!uY$g010aS2gQ1qf8!#7`+2^!#7P%h!#7P4ig011kS2jg012cS2kO1fO!#4^+S2l!t'%Q1]g013XQ1:!tw%mg014XS2ng015:S2o!z\$162S2pg016jS2qfOO1g017^Q2UO1S2rO2g018WS2sQ2gQ2iQ!tF$9aS2t!tF1i2<1xi2=1fn10112<00021012=01S2u!tb'!#QU-2!tO%:U!tq$S2vQ2lQ2sn!#3y&20100S2w!sb'=!s/'@Q1AfOO1!wL&!{y$LO4S2xQ2s!sK'nQ1of8O2S2yg01;[S2z!tA+<eS2{Q2{g01=CS2|!so+k!t$&O1S2}!s~%f8O5!#HO%OQ1LO3S2~!v4$>KS30Q2h!zB63Q18Q1LO2S31O4S32!x=$O2O2!{:/31!{:'!{-'32Q!zj%`Q2aQ2bQ2cQ2dQ!yz7Q2z!vG1!s4-001!s41S33!ur+?QQ19!~{$<O3S34!vN&!vZ%!s{0000!s\+@U!s\05!s?+A_S36g01B<S37!#Cu'Q1CO2S3!u{'9O2S3:g01C5S3;!vv%Q2ifOO4S3<!zn+Q36Q39!#DN%!wL$O2O1S3=!xE-]g01DJg01DgQ38g01EGO2Q1;!sP%>Q!{e1F?Q1;Q3!#Ax$3?!sn,!xj$F\S3@!wD$CQ31O3S3Ag01GVS3BQ2_!s<'O2S3CQ!yT'Q3@g01HQS3D!}`$]!wx%!sh+E!sP-AQ2z!{710!wnA!s4<1!sBA!wT+Hn!wm0F!tX':Q!w,+!vl/!vN/!v</3C!vE'y!uE,!|@'J2S3GQ18f!xT$3Q!{k7!v-&4S3H!{a+S3Ig01J_S3J!|[&!sJ%!{{$g01KkS3K!u2$C!|%%g01M5S3L!~E-31O3!{pR!uI'E!uI93IQ2~!}N-!tL+!}O1H!}OkS3M!y5,!t`:g01N<S3N!vE5Q!v@4OMS3O!v@b!#6r2!z7<1!zafPY!za0P!za[!|w$!#4^2!tldQg!tl0Q!tl]3M!#7IL!tlC!wgZ!s}4S3R!sE1S3S!s73T!su?Q2fO3!#]?$!#@c<Q2uQ!sm3!s_JwQ!t_3!s_6>!s_533Q!uQ3!s_3Ip,2nZQ1I!sa/!#?26f0O4!#8w,!#5X2Q!#>m+2}!sU$!#>`-f0O3O2Q!#>W>f0O2S3UO4S3V!#>V8U!#4,3V!#>Vx!vB$i2>1z!vG$>!wa?!v/L!#[K$!v2-!#c=&3W!v8+2hO2S3XO2Q2f!u$4S3Y!u'D!yaEzQ!sm3!yaF!uH%f0Q!tz%!to:!soLQ1>f0!sojQ1>O2!st$!soAg01RoS3Z!sb$CQ!#QK+O2S3[!wH&0Q2!zD$\g01SIQ20O1O6!wv&N!wv+]f=O6!#`{%N!#GE'!#RV$3^!xY+7O5f3O6!#HA%7O2S3_f!sv$!u=-3_!yM9NO1Q!sr1Q3]O2Q3\O2Q3[!#:YB3[O3e!}|&!tq$!tx&!#vX&fKO6Q1LfE!t]2!sX6Q1L!~W/!u#DQ1L!t}$!vT&Q1L!~Y+0!~Y37!#AD%`!~O67!#?V,!#Wg&3`Q!#W[$HQ2IQ2JQ2KQ2LQ!#Vk+!~O[!vN&=fMO6!#NL-fFO6Q2mg01T^fM!x|%]g01V9Q1<!x_%ag01W@!xE3aQ2gQ21Q2jQ2kO1f!z,,4S3b!v^'mQ2nQ2o!s2$pQ2q!vd$2rO2Q!#Pg%!sg%t!sg1!#PX4!x+'GQ2T!#PQ&Q2vQ3b!#;j3!sQ'=!x`?J!#Ku%2T!#J@$cO4S3d!xsO3c!xs03cO3S3e!xv=!#P&$3cO2S3fO4S3g!y%9f!y%4g!y%z!u`&!#Oo&!uu%!#Oo8Q!#O_&Q36Q!#OU$3!uC'hO2S3iQ!#OE$3c!#Zp$4S3j!wF'!#OE$h!#OE%N!#OE+k!#B-/!yK+!#Nm0Q3@!v&$CQ3fO3S3lQ3BQ2G!s7'O2S3m!#Nc-Q!#N^%F!vT%!s^+n!sK-l!#N^~!#N^4Q!#NN+iQ!v6+!uuG3m!s/'!zN4!#NI$7!#NI+0!#NI6!z$$o!#NI,pQ!#ND$N!sE'!#J}2!z>$!#N:$!|;&3fO3!z$R!u+'n!u593pQ!|9$!#N:/!{_5o!{_kS3q!xi,!t`<N!v6FO!v6b!#N0~!#N00Q!#Mx+!z3Sn!#MxtQ!#Mh+!t\U3q!#Mh~!#MhU!s4^!#<w&!#qn$PQ1CQ2T!#Q1%2UQ1<!#j0%!sN1\!s5&2BQ2V!sH%3g01XW!s5'Q3ZQ1IQ2SO2O4O6O6i2?1HpB212?!#E8&nQ1oQ2>O!$2p$[!#Dd$f0Q2?g01YmfM!sC$O6O4O4O4i2@2HE!sh$@i2A2A!#E=$Ai2B2A4!s2$B!#tl$!#s3/!s/&!sF$?!s+$5!sL+1!sL,!#=t$i2C1e!t1$Ci2D2Rg!s2$D!u,%i2E2Rb!s2$!tU%!su%D!s+$E!tI=i2F1R!sW$F!so'G2L!$5f$Gi2H2L!tl%H!u4?2125i2I4Htop!sT$Ii2J5Hdecl!s5$J!s+$Fi2K6Hshape!s6$Ki2L2mo!s2$Lo").
Qed.

(** GRANT, anonymous PROT_NONE reservation: with a free range, the spec admits a reservation. *)
Lemma mmap_anon_none_grant : forall mo,
  mmap_noaccess_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true ->
  Mmap.mmap_reserve_refusable mo nZ = false ->
  place_declined_b (m_kernel mo) (m_vmmaps mo) (Z_to_bv 64 addr) nZ = false ->
  LMm.task_unmapped_base + nZ <= mmap_top (m_vmmaps mo) ->
  exists eff2 mo2, syscall_spec ia mo (LinuxProcessSemantics.LinuxProcessSem.Monad.Ok eff2 mo2 []) /\ refusal_b ia mo (eff_ret eff2) = false.
Proof.
  ltac2:(KReplay.run1z (kr_t_NodesMm04 ()) [] "#$<Yp%1p%2p%3p'2g0000S10g000fS11g001@S12g01?Qg002cS13g003IS14g003gS15Q!s%1g004LS16O1O1O1S17!s/%O1S18p,4protO2S19Q13Q18p,5flagsO2S1:!s9%g0051S1;O2S1<O3S1=g005OS1>O3Q11Q!t]$[Lf1p,2nZO2g007DS1?!sD,07dS1@g008iS1Af2O1g009`S1Bf2O1!tG'4addrO2S1C!so%4Q1?O3g00:WS1Dg00;3S1Eg00;P!t8,<iQ1Bf3!uH$2g00=`g00?:S1F!tK+?US1Gp,4lenwO1!s{$S1HQ!vl$@OS1Ig00@mS1Jg00AkS1K!t\%!sU$2O1S1L!t=%3S1MO2Q1FQ1HQ1Mg00BUS1Ng00BoS1OQ1OQ1NQ10!s%$Fg00CmS1Pp,2iaf8g00DhS1QQ1Of1f0g00E`S1Rg00F@S1SO1O4S1T!vQ-G6S1U!sc,GlS1Vf1O1O3!u8$O2i203mo2pB0120O2i214eff!s6%1O2f0!tu'1\cf8O1Q!v1-I`S1Wg013XQ1:!xz%X!v7&Y!sK+1`Q19Q1:Q!xd%Z!sG&[!uz&YQ1[!ug$!up3Q!uk'=Q!uH,Q!uC'=Q!u>2!u7'!u//!t&%2!u%+Q1Wf0!x&&!s8%f1Q1>O3pB1!|0$\!s<&0Q!zT,Q1Wf1!x_+]!sQ%Q1]!sQ&2!sg-g00L\f0O1f1n20010!s#$12!s-%0i221b!tn$2!s~$\pB1122!x5$KKQ1Bf?O!{d'S1^f=O2!tQ'^!t4$g00M>f@f0f<O3Q!yJ$NZS1_Q18O1S1`Q1`!we/O=S1aQ1BfA!|8$PRS1bQ1AfAO!uF$!|-%f0O5!ud&DQ1EQ!zv$f0O2!tW+cg00QGS1d!sq&O1O2O2i231a!uC$3O2!w~$!tM0Q!tH%BO1Q!tC%B!tC=cQ!t&%B!t&'!s}%!y+AD!y+7D!y+G!ts4D!ts+D!tsED!ts'!sl3E!sl+E!sl01!v~71!v~+!s}&!sZ$!vg&!uj<H!uj7H!ujG!tv-G!tv+G!tv03!tv74!tv3H!#5y'R?f5Q1BfIO1f0!#3x,S`S1eg00ThS1ff5O2!#6~&UhS1g!uT>L!uT7L!uTAg00VBS1hf6Q1Rg00W@S1iQ1`g00W`S1jQ1_Q14Q!#:L'2O1S1kQ1RQ!sM$Q1`O2S1lO1S1mg00X@S1nQ1lg00X`S1o!sI%f6!#9R&!{x&pO4S1qQ1mO3!tE%Y@S1rO1!s~+g00Z8!t;%sO6S1tQ1g!ug5KQ1Q!v'$hf7Q1kQ1mQ!tL$Q!tG+7Q!t:%u!t:$S1v!t0$!t8$!s~$wf0!s8$SO1O4!vZ4KQ1VQ1w!v[4g00ZWS1xQ1:f6Q1pg00[]S1yg00\WS1zg00]NS1{Q1BfJ!y:%!te%qg00^HS1|!s@+O3!sB/_>S1}!sB-g00`8S1~!s9+g00a3S20!s70hS21!s7/b_S22!s7/cZS23!s},8fJO2O4S24g00dS!vm+J!vm'tQ24!v5>J!v5$tO1S25O3S26!z_'dnS27!sh$!wp%j!sh$!~F%g00ekS28g00g5S29f4f3f2!s]$hBS2:f1f0O2O3Q1Pf5f3!tY%f4f2f!tQ$!#9W%2;Q1Pf4f2!sF&3!s]$!tq&28Q29f5f4f3O3Q2:!sb$2O3S2<!#9k%2<Q1Pf6f4!se&5!tR$4!#9u,iL!tg%!s~$5!#9}:43evs!xz$4i252m'!s2$5i261m!s1$6i273eff!s3$7i281i!s1$8Q!v?72;pB1124!s+$5!s+$6!s+$7!s+$8f0!w?$Q1wfKQ!z5%7Q1pQ1yQ1zQ!y~%KO1O1S2=!ye'uQ!y|%!s>&>!z#,uQ!yz%!s@&?O3Q!yx%!s7&@Q!yv%!s5&AQ!yt%!s5&BQ!yr%!s5&CQ!yp%!s5&DO8fK!ys%E!yX'g00j`S2FQ!xk$k>S2Gg00lDS2Hg00m9g00nB!#GG$n`S2IQ!s%+15!s+$!#GY%!s$,S2J!uC$`Q1C!s/'!#3f$3lenO2S2K!s='9!s/':!sO/g00oE!t#%2S2L!sA'<!u%$`O1O3!s$-2S2Mg00ocS2NO2Q2HQ2Mg010BS2OQ2NO1!s;'Q2OQ!s9'1S2P!s>0PO1S2Q!s90QO1S2R!s90R!#:b$wfKO8S2SQ28!{?%f0Q2:!xi&8!xi3L!t>%T!#5S28!#5S$2U!xy&!sN&V!xy+2U!xy&!s@&W!xy+!s7&X!xy&!s5&Y!xy&!s5&Z!xy&!s5&[!xy&!s5&\O8fLO2O!#3P+2S2]O3i291c!{s$9Q2FQ12Q1?!s+$!}w$12!ud$g010aS2^Q1hf8!#8%/2U!#7q$2_!#7q02`g011kS2ag012cS2bO1fL!#4t+S2c!t'%Q1Xg014XS2dg015:S2e!zX$162S2fg016jS2gfLO1g017^Q2LO1S2hO2g018WS2iQ2^Q2`Q!t7$9aS2j!t71i2:1xi2;1fn10112:00021012;01S2k!tS'!#Lx-2!tO%:UQ1:O1S2lQ2cQ2in!#4$&20100S2m!sb'Z!s/'@Q1AfLO!w['!{u$LO4S2nQ2ig01;[S2o!sm-000S2p!sd'=!s/&!sT$!s;'eQ1ff8O2S2qQ2o!tj+<eS2rg01=CS2s!t=+b!tN&O1S2t!tL%f8O5g01>KS2uQ2_!zR63Q18Q1LO2S2vO4S2w!x?$O2O2!{J/2v!{J&!{>+2wQ!zz/wQ!zn$2XQ2YQ2ZQ2[Q!z27Q!uw0100!v,01!s41S2x!uh+@U!#N5-2y!s?+A_S2zg01B<S2{!#Cp'Q1CO2S2|!uP&}O2S2~g01C5S30!v9%Q2`fLO4S3!xa&Q1WQ2zQ2}!#DI%!vg$O2O1S32!wX-Wg01DJg01DgQ2|g01EGO2Q1;!sP%3Q!{?,Wg01F?Q1;Q2|!sD%4!sn,!x,$F\S35!vq$CQ2vO3S36g01GVS37Q2V!s<'O2S3!}A&Q2q!s/'!x=6!sW&4S39!x3&S3:Q2:g01^?S3;!sF%g01_GS3<!zd-2vO3fL!wn@S3=!u0/J2S3>Q18f!w0$3Q3:O2S3?!t;%KkS3@!wr$C!yO02V!u#&39g01`US3AQ2WQ2|Q1E!s+$!x$$2vO2O2O3!ydb10!xF'35g01HQS3B!zh$T!zv&!w9'C!vy,!|p'Q!u@$!{c%!u;3!u8'!{d/39!{dhS3D!tN'6!tc,!w?+!tc%!vx1g01aQS3E!x;5!vGP!#542!sE1!s4<0!sBO!}h+Hn!~%/3F!ua'~Q!}A+!}$/!|b/!|P/!{z/3=!zo6G!sO'C!xG-6Q3G!ue?0!uetPY!ue0H!ue[CQ3D!#6=L!tlKQg!tl0I!tl]2oQ!#:|2!tl\!zNZ101S3J!s73K!t91S3L!sH3M!sx?Q2]O3!#]}%!#AX;Q2kQ!sm3!s_JmQ!t_3!s_JpQ!uQ3!s_6>!s_6xQ!vC3!s_3Ip,2nZQ1I!sa/!#@o6f0O!#:s-!#6A,2rQ!#@%+2t!sR$f8O5Q!#?o>f0O2S3NO4S3O!#?n73N!#703O!#70/O!#?nu!v<$i2<1z!vA$<!w[?!v%I!#]9$!v+,2_O2S3PO2Q2]!#4x5Q!tlD!yDEoQ!sm3!yDFQ2rf0Q!tg;!sgIQ1>f0!sgDg01RoS3R!sZ$:Q!#Qf+O2S3SO2Q2uQ1vQ1vO2S3Tg01SIQ1vO1O6!#a>%K!#G$'!#R[$3U!w-+7O5f3O6!#Gt%7O2S3Vf!s`$!tw-3V!ww6KO1Q!so1Q3TO2Q3S!yWBQ3SO3e!|@&!ti$!tp&!#q|&fHO6Q1LfB!tU2!sX6Q1L!|s/!twAQ1L!tu$!vM&!|t17!#DM%W!|j67!#@t,!#W]&3WQ!#WQ,3WQ2?O3Q2@Q2AQ2BQ2CQ!#Va+!|j[!vG&=fJO6Q1Zf=O6!#NM-fCO6Q1Xf>O6!#Gx$V9Q1<!xP%Xg01W@!x63XQ2^Q1wQ2aQ2bO1fK!#Q+,3Y!w,'XQ2dQ2e!vc$fQ2g!v`$2hO2Q!#Pa$!sg&j!sg1!#PR4!sv'GQ2K!#PK&Q2lQ3Y!#:c3!sQ'Z!xY?J!#G+&K!#JQ$ZO4S3[!tc$!#<K1!sl'!#DM'[!y:L3Z!y:?!#Oy$3ZO2S3\O4S3]!yE83\!yE4]!yE0]!yEw!uJ&!#Of%Q2zQ!#O\$2|!u$&^O2S3_Q!#OL$3Z!#Z\$4S3`!vN'WQ2zQ3^!#OL%K!#OL+a!#@u/!yA+!#Nt0Q35!ug$CQ3\O3S3bQ37Q2>!s7'O2S3!#AV'V!s\'!w-6!sW&4S3d!#Nj'eQ2:Q!#Ne$3\Q!#N`$!y-&3\O3fK!#N`Af!tt->Q18f7!#N[%eO2S3g!#J\/!x+/2>!wy'dQ3AQ2?!#NQ23\!#NQ+!x<^!#NQ-Q!#NL%=!yI&!vn'h!{$6!u1%!#NL'!z76d!z70d!z7hS3!x|+b!tc,!w'+!vn8!#NG$!wz1!#NG~!#NG]Q!#N7'3_Q!|++!{kG!{G/3f!zF6j!sF'h!x2-bQ3j!#N7~!#N71Q!#N#'!uUThQ3i!#N#qQ!#Mo'!t\V!#Mo~!#MoL!s4i!#>,&!#r}$GQ1CQ2K!#Q8%2LQ1<!#k4%!sN1S!s5&29Q2M!sH%3g01XW!s5'Q3RQ1IQ2JO2O4O6O6i2=1HpB212=!#Eq&eQ1fQ25O!$-'$1!$/>%?!#EW&f0Q26g01YmfJ!sM$O6O4O4O4i2>2HE!sr$>i2?2A!sW%?i2@2A4!s2$@!#v,$!#tL/!s/&!sF$=!s+$3!sL+1!sL,!#?4$i2A1e!t1$Ai2B1R!s1$B!u6%i2C2G!tB%Ci2D2G!#{=$D!tB?2123i2E2L1!sR$Ei2F2L!tZ%F!s^EG4Htop!sT$Gi2H5Hdecl!s5$H!s+$Bi2I6Hshape!s6$Ii2J2mo!s2$Jo").
Qed.

(* [comment removed for export] *)
(*                port727: + OPTION 4's window premise (the grant needs it). The decline is read off the step
   itself: an Ok answer of the modeled arm is past [place_declined_b]. The success guard is linux_place_is. *)
Lemma nstep_mmap_rw_err_refusable : forall mo rsp mo' evs e,
  mmap_modeled_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true ->
  LMm.task_unmapped_base + nZ <= mmap_top (m_vmmaps mo) ->
  nstep (NMmap addr len prot flags) mo rsp mo' evs ->
  errno_of (eff_ret rsp) = Some e ->
  e = ENOMEM /\ Mmap.mmap_grant_refusable (Z_to_bv 64 flags) mo nZ = true /\ mo' = mo /\ evs = [].
Proof.
  intros mo rsp mo' evs e Hshape Htop H He. destruct anon_len_facts as [L0 L1].
  pose proof H as Hst0.
  apply nstep_mmap_fwd04 in H. destruct H as [H _]. unfold check_mmap in H. fold lenw in H.                  
  rewrite anon_off_ok, (anon_of_modeled Hshape), L0, Hshape in H. cbv iota beta in H.
  rewrite L1 in H.
  destruct (place_declined_b (m_kernel mo) (m_vmmaps mo) (Z_to_bv 64 addr) nZ) eqn:Hdecl; [discriminate|].
  destruct rsp as [r ws zs us cs ci]. cbn [eff_ret] in He.
  destruct ws; [|discriminate]. destruct us; [|destruct zs; discriminate].
  destruct cs; [|destruct zs; discriminate]. destruct ci; [|destruct zs; discriminate].
  fold nZ in H.
  case_errno_in_eqn H Herr.
  - apply errno_ret_in_true in Herr as (e0 & He0 & ->). destruct He0 as [<- | []].
    destruct zs; [|discriminate]. injection H as <- <-.
    rewrite errno_of_errno_ret in He by (unfold ENOMEM; lia). injection He as <-.
    split; [reflexivity|]. split; [| auto].
    destruct (Mmap.mmap_grant_refusable (Z_to_bv 64 flags) mo nZ) eqn:R; [reflexivity|]. exfalso.
    destruct (mmap_anon_rw_grant mo Hshape R Hdecl Htop) as (eff2 & mo2 & Hs2 & Hnr2).
    exact (nstep_refusal_no_grant (NMmap addr len prot flags) ia mo _ _ _ eff2 mo2 [] eq_refl Hst0 ia_off (ia_refusal_enomem mo) Hs2 Hnr2).
  - exfalso. cbv zeta in H.
    match type of H with (if ?c then _ else _) = _ => destruct c eqn:E; [|discriminate] end.
    apply andb_prop in E as [E _]. apply andb_prop in E as [E _].
    pose proof (mmap_len_bound len ltac:(lia)) as LB. fold nZ in LB.
    assert (HnAl : nZ mod page_size = 0) by (subst nZ; unfold mmap_len; apply LPl.page_round_up_Z_aligned).
    assert (HnPos : 0 < nZ) by lia.
    destruct (LPl.linux_place_is_admissible _ _ _ _ _ HnPos HnAl E) as (_ & _ & Etop & _).
    rewrite (errno_of_below_top r (m_vmmaps mo) nZ ltac:(lia) Etop) in He. discriminate.
Qed.

(* [comment removed for export] *)
Lemma nstep_mmap_none_err_refusable : forall mo rsp mo' evs e,
  mmap_noaccess_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true ->
  LMm.task_unmapped_base + nZ <= mmap_top (m_vmmaps mo) ->
  nstep (NMmap addr len prot flags) mo rsp mo' evs ->
  errno_of (eff_ret rsp) = Some e ->
  e = ENOMEM /\ Mmap.mmap_reserve_refusable mo nZ = true /\ mo' = mo /\ evs = [].
Proof.
  intros mo rsp mo' evs e Hshape Htop H He. destruct anon_len_facts as [L0 L1].
  destruct (anon_of_noaccess Hshape) as [G2 G3].
  pose proof H as Hst0.
  apply nstep_mmap_fwd04 in H. destruct H as [H _]. unfold check_mmap in H. fold lenw in H.                  
  rewrite anon_off_ok, G2, L0, G3, Hshape in H. cbv iota beta in H.
  rewrite L1 in H.
  destruct (place_declined_b (m_kernel mo) (m_vmmaps mo) (Z_to_bv 64 addr) nZ) eqn:Hdecl; [discriminate|].
  destruct rsp as [r ws zs us cs ci]. cbn [eff_ret] in He.
  destruct ws; [|discriminate]. destruct zs; [|discriminate].
  destruct cs; [|destruct us; discriminate]. destruct ci; [|destruct us; discriminate].
  fold nZ in H.
  case_errno_in_eqn H Herr.
  - apply errno_ret_in_true in Herr as (e0 & He0 & ->). destruct He0 as [<- | []].
    destruct us; [|discriminate]. injection H as <- <-.
    rewrite errno_of_errno_ret in He by (unfold ENOMEM; lia). injection He as <-.
    split; [reflexivity|]. split; [| auto].
    destruct (Mmap.mmap_reserve_refusable mo nZ) eqn:R; [reflexivity|]. exfalso.
    destruct (mmap_anon_none_grant mo Hshape R Hdecl Htop) as (eff2 & mo2 & Hs2 & Hnr2).
    exact (nstep_refusal_no_grant (NMmap addr len prot flags) ia mo _ _ _ eff2 mo2 [] eq_refl Hst0 ia_off (ia_refusal_enomem mo) Hs2 Hnr2).
  - exfalso. cbv zeta in H.
    match type of H with (if ?c then _ else _) = _ => destruct c eqn:E; [|discriminate] end.
    apply andb_prop in E as [E _].
    pose proof (mmap_len_bound len ltac:(lia)) as LB. fold nZ in LB.
    assert (HnAl : nZ mod page_size = 0) by (subst nZ; unfold mmap_len; apply LPl.page_round_up_Z_aligned).
    assert (HnPos : 0 < nZ) by lia.
    destruct (LPl.linux_place_is_admissible _ _ _ _ _ HnPos HnAl E) as (_ & _ & Etop & _).
    rewrite (errno_of_below_top r (m_vmmaps mo) nZ ltac:(lia) Etop) in He. discriminate.
Qed.
End AnonMmap.

Section FixedMmap.
Variables (a len prot flags : Z).
Hypothesis Hlen : 0 < len < 2^64.
Hypothesis Ha : 0 <= a.
Hypothesis Hal : a mod 4096 = 0.
Hypothesis Hwrap : a + mmap_len len < 2^64.

Let aw := Z_to_bv 64 a.
Let lenw := Z_to_bv 64 len.
Let nZ := mmap_len len.
Let nw := Z_to_bv 64 nZ.
Let ifx := pure_input 222 [Z_to_bv 64 a; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags;
                           Z_to_bv 64 (-1); Z_to_bv 64 0].

Lemma fixed_len_facts : w_is0 lenw = false /\ page_round_up_Z (bv_unsigned lenw) = nZ /\ bv_unsigned aw = a.
Proof.
  pose proof (mmap_len_bound len ltac:(lia)).
  repeat split.
  - subst lenw. rewrite w_is0_lit by lia. apply Z.eqb_neq. lia.
  - subst lenw nZ. rewrite unsigned_lit by lia. reflexivity.
  - subst aw. apply unsigned_lit. lia.
Qed.

(* [comment removed for export] *)
Lemma fixed_gate_wrap : (two_pow_64 <=? bv_unsigned aw + page_round_up_Z (bv_unsigned lenw)) = false.
Proof.
  destruct fixed_len_facts as (_ & -> & ->). apply Z.leb_gt. unfold two_pow_64. subst nZ. lia.
Qed.
Lemma fixed_gate_align : negb (Z.eqb (bv_unsigned aw mod page_size) 0) = false.
Proof. destruct fixed_len_facts as (_ & _ & ->). rewrite page_size_4096, Hal. reflexivity. Qed.

(* [comment removed for export] *)
Lemma fixed_shape_pre :
  mmap_fixed_noaccess_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0)
  || mmap_fixed_rw_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0)
  || mmap_noreplace_noaccess_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0)
  || mmap_noreplace_rw_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true ->
  negb (mmap_off_aligned_b (Z_to_bv 64 0)) = false
  /\ negb (mmap_anon_b (Z_to_bv 64 flags)) = false
  /\ mmap_modeled_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = false
  /\ mmap_noaccess_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = false.
Proof.
  intros Hs.
  assert (CORE : mmap_flags_core (Z_to_bv 64 flags) = MAP_PRIVATE + MAP_ANONYMOUS + MAP_FIXED
                 \/ mmap_flags_core (Z_to_bv 64 flags) = MAP_PRIVATE + MAP_ANONYMOUS + MAP_FIXED_NOREPLACE
                 \/ mmap_flags_core (Z_to_bv 64 flags) = MAP_PRIVATE + MAP_ANONYMOUS + MAP_FIXED + MAP_FIXED_NOREPLACE).
  { destruct (mmap_fixed_noaccess_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0)) eqn:S1.
    { unfold mmap_fixed_noaccess_b in S1. apply andb_prop in S1 as [S1 _]. apply andb_prop in S1 as [_ Hc].
      apply Z.eqb_eq in Hc. auto. }
    destruct (mmap_fixed_rw_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0)) eqn:S2.
    { unfold mmap_fixed_rw_b in S2. apply andb_prop in S2 as [S2 _]. apply andb_prop in S2 as [_ Hc].
      apply Z.eqb_eq in Hc. auto. }
    destruct (mmap_noreplace_noaccess_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0)) eqn:S3.
    { unfold mmap_noreplace_noaccess_b in S3. apply andb_prop in S3 as [S3 _]. apply andb_prop in S3 as [_ Hc].
      unfold mmap_noreplace_flags_b in Hc. apply orb_prop in Hc as [Hc|Hc]; apply Z.eqb_eq in Hc; auto. }
    destruct (mmap_noreplace_rw_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0)) eqn:S4.
    { unfold mmap_noreplace_rw_b in S4. apply andb_prop in S4 as [S4 _]. apply andb_prop in S4 as [_ Hc].
      unfold mmap_noreplace_flags_b in Hc. apply orb_prop in Hc as [Hc|Hc]; apply Z.eqb_eq in Hc; auto. }
    discriminate Hs. }
  assert (BIT : Z.testbit (mmap_flags_core (Z_to_bv 64 flags)) 5 = true)
    by (destruct CORE as [-> |[-> | ->]]; reflexivity).
  unfold mmap_flags_core in BIT. rewrite Z.ldiff_spec in BIT. apply andb_prop in BIT as [BIT _].
  split; [reflexivity|]. split.
  { unfold mmap_anon_b. apply negb_false_iff, negb_true_iff, Z.eqb_neq. intros Z0.
    assert (T' : Z.testbit (Z.land (bv_unsigned (Z_to_bv 64 flags)) MAP_ANONYMOUS) 5 = true) by (rewrite Z.land_spec, BIT; reflexivity).
    rewrite Z0 in T'. discriminate. }
  assert (NE : Z.eqb (mmap_flags_core (Z_to_bv 64 flags)) (MAP_PRIVATE + MAP_ANONYMOUS) = false)
    by (destruct CORE as [-> |[-> | ->]]; reflexivity).
  unfold mmap_modeled_b, mmap_noaccess_b. rewrite NE, !andb_false_r. auto.
Qed.

Lemma ifx_off : injected_family_off alloc_forced_cfg ifx = true.
Proof. reflexivity. Qed.

Lemma ifx_refusal_enomem : forall mo, refusal_b ifx mo (errno_ret ENOMEM) = true.
Proof. intros mo. reflexivity. Qed.

Lemma ifx_refusal_errno_in : forall mo r, refusal_b ifx mo r = errno_ret_in mmap_errnos r.
Proof. intros mo r. reflexivity. Qed.

(** GRANT, MAP_FIXED PROT_NONE: in each of the arm's three ledger cases the replacement at [aw] is
    admitted (never charged, range given). *)
Lemma fixed_none_grant : forall mo,
  mmap_fixed_noaccess_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true ->
  a + nZ <= alloc_top (m_vmmaps mo) -> 0 < a ->
  (region_free (vm_reserved (m_vmmaps mo)) aw nw && map_contains (vm_maps (m_vmmaps mo)) aw nw = true
   \/ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) aw nw = true
   \/ region_free (vm_reserved (m_vmmaps mo)) aw nw = true) ->
  errno_ret_in mmap_errnos aw = false ->
  exists mo2, check_mmap aw lenw (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 (-1)) (Z_to_bv 64 0)
                (mkEffectU aw [] [] [(aw, nw)] [] []) mo = CheckOk mo2 [].
Proof.
  intros mo Hshape Htop Hpos Hreg HEaw. destruct fixed_len_facts as (L0 & L1 & La).
  destruct (fixed_shape_pre ltac:(rewrite Hshape; reflexivity)) as (G1 & G2 & G3 & G4).
  unfold check_mmap. rewrite G1, G2, L0, G3, G4, Hshape. cbv iota beta zeta.
  rewrite fixed_gate_wrap, fixed_gate_align, L1.
  replace (bv_unsigned aw + nZ <=? alloc_top (m_vmmaps mo)) with true by (symmetry; apply Z.leb_le; lia).
  replace (0 <? bv_unsigned aw) with true by (symmetry; apply Z.ltb_lt; lia).
  cbn [negb]. cbv iota. fold nw.
  destruct (region_free (vm_reserved (m_vmmaps mo)) aw nw && map_contains (vm_maps (m_vmmaps mo)) aw nw) eqn:S1.
  - rewrite HEaw, bv_eqb_refl, listNN_eqb_refl_fo. cbn [andb]. eexists. reflexivity.
  - destruct (region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) aw nw) eqn:S2.
    + rewrite HEaw, bv_eqb_refl, listNN_eqb_refl_fo. cbn [andb]. eexists. reflexivity.
    + destruct (region_free (vm_reserved (m_vmmaps mo)) aw nw) eqn:S3.
      * rewrite HEaw, bv_eqb_refl, listNN_eqb_refl_fo. cbn [andb]. eexists. reflexivity.
      * exfalso. destruct Hreg as [R|[R|R]]; congruence.
Qed.

(** Under patch 04 this arm offered no errno at all; on the unpatched spec its two -ENOMEM resolutions
    are refusals beside the always-admitted replacement, so the filtered node relation has none. *)
Lemma nstep_mmap_fixed_none_no_err : forall mo rsp mo' evs,
  mmap_fixed_noaccess_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true ->
  nstep (NMmap a len prot flags) mo rsp mo' evs ->
  errno_of (eff_ret rsp) = None /\ eff_ret rsp = aw /\ evs = [].
Proof.
  intros mo rsp mo' evs Hshape H. destruct fixed_len_facts as (L0 & L1 & La).
  destruct (fixed_shape_pre ltac:(rewrite Hshape; reflexivity)) as (G1 & G2 & G3 & G4).
  pose proof H as Hst0.
  apply nstep_mmap_fwd04 in H. destruct H as [H _]. unfold check_mmap in H. fold lenw aw in H.                  
  rewrite G1, G2, L0, G3, G4, Hshape in H. cbv iota beta in H. cbv zeta in H.
  rewrite fixed_gate_wrap in H.
  destruct (negb (bv_unsigned aw + page_round_up_Z (bv_unsigned lenw) <=? alloc_top (m_vmmaps mo))) eqn:Gt; [discriminate|].
  rewrite fixed_gate_align in H.
  destruct (negb (0 <? bv_unsigned aw)) eqn:Gp; [discriminate|].
  apply negb_false_iff, Z.leb_le in Gt. rewrite L1, La in Gt.
  apply negb_false_iff, Z.ltb_lt in Gp. rewrite La in Gp.
  pose proof (mmap_len_bound len ltac:(lia)) as LB.
  assert (NOERR : errno_of aw = None) by (apply (errno_of_below_top aw (m_vmmaps mo) nZ); [subst nZ; lia| rewrite La; exact Gt]).
  assert (HEaw : errno_ret_in mmap_errnos aw = false).
  { unfold errno_ret_in, mmap_errnos. cbn [existsb]. rewrite bv_eqb_sym.
    rewrite (bv_eqb_errno_small ENOMEM aw NOERR) by (unfold ENOMEM; lia). reflexivity. }
  rewrite L1 in H. fold nw in H.
  destruct rsp as [r ws zs us cs ci]. cbn [eff_ret].
  destruct (region_free (vm_reserved (m_vmmaps mo)) aw nw && map_contains (vm_maps (m_vmmaps mo)) aw nw) eqn:S1.
  2: destruct (region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) aw nw) eqn:S2.
  3: destruct (region_free (vm_reserved (m_vmmaps mo)) aw nw) eqn:S3; [|discriminate].
  all: assert (Hreg : region_free (vm_reserved (m_vmmaps mo)) aw nw && map_contains (vm_maps (m_vmmaps mo)) aw nw = true
                      \/ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) aw nw = true
                      \/ region_free (vm_reserved (m_vmmaps mo)) aw nw = true)
         by first [left; assumption | right; left; assumption | right; right; assumption].
  all: destruct ws; [|discriminate]; destruct zs; [|discriminate];
       destruct cs; [|destruct us; discriminate]; destruct ci; [|destruct us; discriminate].
  all: case_errno_in_eqn H Herr;
    [ exfalso; apply errno_ret_in_true in Herr as (e0 & He0 & ->); destruct He0 as [<- | []];
      destruct (fixed_none_grant mo Hshape Gt Gp Hreg HEaw) as [mo2 Hc2];
      apply (nstep_refusal_no_grant (NMmap a len prot flags) ifx mo _ _ _ (mkEffectU aw [] [] [(aw, nw)] [] []) mo2 [] eq_refl Hst0
               ifx_off (ifx_refusal_enomem mo));
      [ apply check_syscall_ok_iff; dispatch_pure check_syscall_mmap; exact Hc2
      | rewrite ifx_refusal_errno_in; exact HEaw ]
    | ].
  all: cbn [andb] in H; cbv iota in H.
  all: destruct (bv_eqb r aw && _) eqn:E; [|discriminate]; apply andb_prop in E as [E _]; apply bv_eqb_eq in E; subst r.
  all: injection H as _ <-; auto.
Qed.
End FixedMmap.

Section Mprotect.
Variables (a len : Z).
Hypothesis Hlen : 0 < len < 2^64.
Hypothesis Ha : 0 <= a.
Hypothesis Hal : a mod 4096 = 0.
Hypothesis Hwrap : a + mmap_len len < 2^64.

Let aw := Z_to_bv 64 a.
Let nZ := mmap_len len.
Let nw := Z_to_bv 64 nZ.
Let ipx := pure_input 226 [Z_to_bv 64 a; Z_to_bv 64 len; Z_to_bv 64 (PROT_READ + PROT_WRITE)].

Lemma ipx_off : injected_family_off alloc_forced_cfg ipx = true.
Proof. reflexivity. Qed.

Lemma ipx_refusal_enomem : forall mo, refusal_b ipx mo (errno_ret ENOMEM) = true.
Proof. intros mo. reflexivity. Qed.

Lemma ipx_refusal_zero : forall mo, refusal_b ipx mo (Z_to_bv 64 0) = false.
Proof. intros mo. reflexivity. Qed.

(*                port727: 727298f3's check_mprotect answers unmodeled for a range meeting the vDSO pair
   (Checks/Sys/Mm/Mprotect.v l.32-37), ahead of the arms below. An Ok answer is past that test. *)
Lemma mprotect_rw_vdso : forall eff mo mo' evs,
  check_mprotect aw (Z_to_bv 64 len) (Z_to_bv 64 (PROT_READ + PROT_WRITE)) eff mo = CheckOk mo' evs ->
  region_free (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo))) aw nw = true.
Proof.
  intros eff mo mo' evs H. pose proof (mmap_len_bound len ltac:(lia)) as LB.
  unfold check_mprotect in H.
  assert (La : bv_unsigned aw = a) by (subst aw; apply unsigned_lit; lia).
  assert (Ll : bv_unsigned (Z_to_bv 64 len) = len) by (apply unsigned_lit; lia).
  change (mprotect_grows_conflict_b (Z_to_bv 64 (PROT_READ + PROT_WRITE))) with false in H.
  rewrite La, page_size_4096, Hal in H. cbn [Z.eqb negb] in H.
  rewrite w_is0_lit in H by lia. replace (len =? 0) with false in H by (symmetry; apply Z.eqb_neq; lia).
  rewrite Ll in H. fold (mmap_len len) in H. fold nZ in H.
  replace (two_pow_64 <=? a + nZ) with false in H by (symmetry; apply Z.leb_gt; unfold two_pow_64; subst nZ; lia).
  change (negb (mprotect_modeled_b (Z_to_bv 64 (PROT_READ + PROT_WRITE)))) with false in H. cbv iota zeta in H. fold nw in H.
  destruct (region_free (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo))) aw nw); [reflexivity| discriminate H].
Qed.

(** The guard of the exposing arm, read off the checker the same way the step lemma reads it. *)
(*                port727: + the vDSO premise (statement change, the CHANGE-LIST row 15 mprotect pattern). *)
Lemma mprotect_rw_unfold : forall eff mo,
  region_free (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo))) aw nw = true ->
  check_mprotect aw (Z_to_bv 64 len) (Z_to_bv 64 (PROT_READ + PROT_WRITE)) eff mo =
  if map_contains (vm_noaccess (m_vmmaps mo)) aw nw && map_contains (vm_maps (m_vmmaps mo)) aw nw then
    match eff with
    | mkEffectU r [] zs [] [] [] =>
        if errno_ret_in mprotect_errnos r
        then match zs with [] => CheckOk mo [] | _ => CheckReject end
        else if mprotect_budget_ok mo aw nw && w_is0 r && listNN_eqb zs [(aw, nw)]
        then CheckOk (mprotect_model_next mo aw nw) []
        else CheckReject
    | _ => CheckReject
    end
  else if map_contains (vm_maps (m_vmmaps mo)) aw nw && region_free (vm_noaccess (m_vmmaps mo)) aw nw then
    match eff with
    | mkEffectU r [] [] [] [] [] => if w_is0 r then CheckOk mo [] else CheckReject
    | _ => CheckReject
    end
  else CheckUnmodeled.
Proof.
  intros eff mo Hv. pose proof (mmap_len_bound len ltac:(lia)) as LB.
  unfold check_mprotect.
  assert (La : bv_unsigned aw = a) by (subst aw; apply unsigned_lit; lia).
  assert (Ll : bv_unsigned (Z_to_bv 64 len) = len) by (apply unsigned_lit; lia).
  change (mprotect_grows_conflict_b (Z_to_bv 64 (PROT_READ + PROT_WRITE))) with false.
  rewrite La, page_size_4096, Hal. cbn [Z.eqb negb].
  rewrite w_is0_lit by lia. replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite Ll. fold (mmap_len len). fold nZ.
  replace (two_pow_64 <=? a + nZ) with false by (symmetry; apply Z.leb_gt; unfold two_pow_64; subst nZ; lia).
  change (negb (mprotect_modeled_b (Z_to_bv 64 (PROT_READ + PROT_WRITE)))) with false. cbv iota zeta. fold nw.
  rewrite Hv. reflexivity.
Qed.

(** GRANT, mprotect exposing a reserved range: with the commit charge fitting, the exposure is admitted. *)
Lemma mprotect_rw_grant : forall mo,
  map_contains (vm_noaccess (m_vmmaps mo)) aw nw = true ->
  map_contains (vm_maps (m_vmmaps mo)) aw nw = true ->
  Mprotect.mprotect_refusable mo aw nw = false ->
  region_free (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo))) aw nw = true ->
  exists mo2, check_mprotect aw (Z_to_bv 64 len) (Z_to_bv 64 (PROT_READ + PROT_WRITE))
                (mkEffectU (Z_to_bv 64 0) [] [(aw, nw)] [] [] []) mo = CheckOk mo2 [].
Proof.
  intros mo C1 C2 R Hv. unfold Mprotect.mprotect_refusable in R. apply negb_false_iff in R.
  rewrite (mprotect_rw_unfold _ _ Hv), C1, C2. cbn [andb]. cbv iota.
  replace (errno_ret_in mprotect_errnos (Z_to_bv 64 0)) with false by reflexivity.
  rewrite R, listNN_eqb_refl_fo. replace (w_is0 (Z_to_bv 64 0)) with true by reflexivity. cbn [andb].
  eexists. reflexivity.
Qed.

Lemma nstep_mprotect_err_refusable : forall mo rsp mo' evs e,
  nstep (NMprotect a len (PROT_READ + PROT_WRITE)) mo rsp mo' evs ->
  errno_of (eff_ret rsp) = Some e ->
  let h := m_vmmaps mo in
  e = ENOMEM /\ mo' = mo /\ evs = []
  /\ map_contains (vm_noaccess h) aw nw = true /\ map_contains (vm_maps h) aw nw = true
  /\ Mprotect.mprotect_refusable mo aw nw = true.
Proof.
  intros mo rsp mo' evs e H He. pose proof (mmap_len_bound len ltac:(lia)) as LB.
  pose proof H as Hst0.
  apply -> nstep_mprotect_iff in H. destruct H as [H _]. fold aw in H.
  pose proof (mprotect_rw_vdso _ _ _ _ H) as Hv. rewrite (mprotect_rw_unfold _ _ Hv) in H.
  destruct rsp as [r ws zs us cs ci]. cbn [eff_ret] in He.
  destruct (map_contains (vm_noaccess (m_vmmaps mo)) aw nw && map_contains (vm_maps (m_vmmaps mo)) aw nw) eqn:S1.
  - apply andb_prop in S1 as [C1 C2].
    destruct ws; [|discriminate]. destruct us; [|destruct zs; discriminate]. destruct cs; [|destruct zs; discriminate]. destruct ci; [|destruct zs; discriminate].
    case_errno_in_eqn H Herr.
    + apply errno_ret_in_true in Herr as (e0 & He0 & ->).
      assert (Ee0 : e0 = ENOMEM) by (destruct He0 as [<- | []]; reflexivity). subst e0.
      rewrite errno_of_errno_ret in He by (unfold ENOMEM; lia). injection He as <-.
      destruct zs; [|discriminate]. injection H as <- <-.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact C1|]. split; [exact C2|].
      destruct (Mprotect.mprotect_refusable mo aw nw) eqn:R; [reflexivity|]. exfalso.
      destruct (mprotect_rw_grant mo C1 C2 R Hv) as [mo2 Hc2].
      apply (nstep_refusal_no_grant (NMprotect a len (PROT_READ + PROT_WRITE)) ipx mo _ _ _ (mkEffectU (Z_to_bv 64 0) [] [(aw, nw)] [] [] []) mo2 [] eq_refl
               Hst0 ipx_off (ipx_refusal_enomem mo)).
      * apply check_syscall_ok_iff. dispatch_pure check_syscall_mprotect. exact Hc2.
      * exact (ipx_refusal_zero mo).
    + exfalso. destruct (mprotect_budget_ok mo aw nw && w_is0 r && _) eqn:E; [|discriminate].
      apply andb_prop in E as [E _]. apply andb_prop in E as [_ E]. unfold w_is0 in E. apply bv_eqb_eq in E. subst r.
      rewrite errno_of_lit in He by lia. discriminate.
  - exfalso. destruct (map_contains (vm_maps (m_vmmaps mo)) aw nw && region_free (vm_noaccess (m_vmmaps mo)) aw nw); [|discriminate].
    destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
    destruct (w_is0 r) eqn:E; [|discriminate]. unfold w_is0 in E. apply bv_eqb_eq in E. subst r.
    rewrite errno_of_lit in He by lia. discriminate.
Qed.

(* [comment removed for export] *)
Lemma mprotect_refusable_false_intro : forall mo,
  vm_backing_used (mprotect_model_next mo aw nw) <= vm_limit (m_vmmaps mo) ->
  Mprotect.mprotect_refusable mo aw nw = false.
Proof.
  intros mo Hb. unfold Mprotect.mprotect_refusable, mprotect_budget_ok, vm_backing_within_limit.
  unfold mprotect_model_next in *. rewrite m_vmmaps_with_vmmaps. cbn [vm_limit].
  rewrite (proj2 (Z.leb_le _ _) Hb). reflexivity.
Qed.
End Mprotect.

