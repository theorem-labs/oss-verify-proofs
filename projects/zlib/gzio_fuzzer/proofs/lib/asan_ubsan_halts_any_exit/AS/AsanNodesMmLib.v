(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the mmap, mprotect and munmap lemmas follow Linux's placement search (the grant gate takes the hint and is unpacked through Placement), take the declined-hint and vDSO-pair premises the new checks ask, show each call's check does not read memory (sys_rob), and keep the plan invariant's new facts (vDSO pair in the reserved list, mappings clear of it, allocation ceiling, channel reader); taken in part from projects/simdjson/fuzz_ondemand/proofs/lib/AS/AsanNodesMmLib.v, 264 lines within its lines 11-4188. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanNodesMmLib.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 291 of its 3786 lines of code are new or changed and 357 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap Mprotect.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import
  ExecutableSpecs Placement.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.FO.P04 Require Import Mmap Mprotect.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import
  PropExec CatExec CatSim SeqExec StoreOk ShapeAlg SpinAlg AgentLib AgentNodes Nodes AllocSim
  AsanAcct AsanAcctShape AsanPlacement BackingAlgebra MmapSim RefNodes NoReserve NodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AxSymExec3 AxSymExec3Sound AxSymRun3 AsanPlanCore AsanPlan AsanPlanSound.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AsanCeil.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import LiaFastAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_AsanNodesMmLib () := KReplay.lz_vm "##j;I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes4list00!sF=prod!sF/!tv4Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2AS>BackingAlgebra6ivs_wfC56Stdlib6ZArith6BinInt1Z2le!u'25Logic2or00!s\<3addC!w]@;bv_unsignedC4ELinuxProcessSemantics?!s<25State9page_size!v-h8PropExec9u64_rang!ug93and!y_@Z01!vd>t!vJ=pow!s}@2C!yL;8list_ind!wi9eq!z0?bool00!wBQ>!wB$in!vF%s!scQ=maps_subtractK!|9A1K!uI;1!s`B2K!|sA1!|Uw?!|U%_cons_inv!t2w5iv_wfC!v678eq_ind_r!yA<3orb!wuQ;iv!ws+!s}<4andb!{A=leb!t`=fs!s~=3sndC3!#3G$7tactics<f_equal_help!tB>tb!#4%@7Z_to_bv!si=min!sC=su!ug>max!sC<8ltb_spec!}J<8BoolSpec!#3o-!}n82!t4>e!t4%!shB1!y_89False_ind!t/=max!t/$!sH>in!sHA>pow_pos_nonneg!#4m74True!#9Z=:pow!sf+!sJ&9micromega:ZM!s1';!s_%!}<$00K!sR56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula08!sh6=Ring!t{+7!sQ'0C!su;5eK!#8A4!xM-uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!sI22!t?D3Op205!#BjF!t`F!#9@=!vb$!sF=6option!u#K!uqF4!wVF3!y%<8B!sJ&!sH6!{p-CZ!sT$Checker_sound!sXA=!sX0!sR6!{f&4f!#?l:5False!zN8!}Z;!vtE5Psatz06!sOK!#>R<3nat!sEC1!t5K4!xV>3Pol!yh/!#Co53!vBN!}vG6!sJF5!{$I!t=7!#5Q+1!y/+4Bool!s'$;orb_false_r!#HwhAgentLib7u64_lit!|cE7!#?F<app!#C&hAsanNodesMmLibB!#GG0_!t5zC!t52cons!#;o;6modulo!#Pj=N00!#Ai@5bv_eq!#A,=ul!sC=div!#3?5;ZifyClasses7rew_iffI!}=@0!x<<6length!#F^J3RunAsegments_reservedC:!zchsanPlan2AP5n_re!w]>of_nat!v9B5mkrel!#C277iff_sym!t034Znat5Nat2Z7inj_iff!sI>9i!#Bd&!tX69SatDivModCZ_mod!sP&!sW'!vPs6img_lo!tWCdiv!tW~!tW+hi!x&<7div_mod!w^83no!#UD<=mod_pos_bou!#CK=:comparison!#J&=!sL/2!#S77!#Gk$!#RQh9LiaFastAS9zify_done!v@=!ti%e!#9yE7!#7oD5!xPt3KHI!#<]M3!#>AJ5!sOK7!#^4VbaseI!v%g:AxSymExec33AX26kentry00!w-h=!w-'Sound3APS<kimg_in_hull!zg,5Lists7ListDef6Forall02!uXw5saddr00!t&w4expr!#:=3!#7K%and_in!#9Tt:shadow_off!~X83and01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.

Local Set Keyed Unification.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope Z_scope.

Import AX2. Import AX2S. Import AP. Import APS.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition RES_hull_def (SEGS : list Segment) (A : AP.atable) : Prop :=
  Forall (fun iv : word * word => img_lo A <= bv_unsigned (fst iv)
                                  /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= img_hi A)
         (segments_reserved SEGS).

Lemma in_ivs_covered : forall z l, in_ivs z l = covered l z.
Proof.
  intros z l. unfold in_ivs, covered, in_iv, in_rng, B, S. reflexivity.
Qed.

Lemma in_ivs_cons : forall z iv l,
  in_ivs z (iv :: l) = (((bv_unsigned (fst iv) <=? z) && (z <? bv_unsigned (fst iv) + bv_unsigned (snd iv))) || in_ivs z l)%bool.
Proof. reflexivity. Qed.

Lemma in_ivs_app : forall z l1 l2, in_ivs z (l1 ++ l2) = (in_ivs z l1 || in_ivs z l2)%bool.
Proof. intros. unfold in_ivs. apply existsb_app. Qed.

Lemma in_ivs_true' : forall z l, in_ivs z l = true <-> exists iv, In iv l /\ bv_unsigned (fst iv) <= z < bv_unsigned (fst iv) + bv_unsigned (snd iv).
Proof.
  intros z l. unfold in_ivs. rewrite existsb_exists. split.
  - intros [iv [Hin Hb]]. apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. eauto.
  - intros [iv [Hin Hb]]. exists iv. split; [exact Hin|]. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

Lemma in_ivs_false : forall z l,
  in_ivs z l = false <-> forall iv, In iv l -> ~ (bv_unsigned (fst iv) <= z < bv_unsigned (fst iv) + bv_unsigned (snd iv)).
Proof.
  intros z l. split.
  - intros H iv Hin Hz. assert (T : in_ivs z l = true) by (apply (proj2 (in_ivs_true' z l)); eauto). congruence.
  - intros H. destruct (in_ivs z l) eqn:E; [|reflexivity]. exfalso.
    apply in_ivs_true' in E as [iv [Hin Hz]]. exact (H iv Hin Hz).
Qed.

Lemma sum_sizes_live : forall l, sum_sizes l = live_bytes l.
Proof. induction l as [|[a s] l IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma sum_sizes_app : forall l1 l2, sum_sizes (l1 ++ l2) = sum_sizes l1 + sum_sizes l2.
Proof. intros. rewrite !sum_sizes_live. apply live_bytes_app. Qed.

Lemma region_free_sem : forall l (lo n : word) z,
  region_free l lo n = true -> 0 < bv_unsigned n ->
  bv_unsigned lo <= z < bv_unsigned lo + bv_unsigned n -> in_ivs z l = false.
Proof.
  intros l lo n z Hrf Hn Hz. apply (proj2 (in_ivs_false z l)). intros [b s] Hin Hin2. cbn [fst snd] in Hin2.
  pose proof (region_free_In l lo n b s Hrf Hin) as Hov. lia.
Qed.

Lemma region_free_app : forall l1 l2 lo n,
  region_free (l1 ++ l2) lo n = (region_free l1 lo n && region_free l2 lo n)%bool.
Proof. induction l1 as [|[a s] l1 IH]; intros; cbn; [reflexivity|]. rewrite IH, andb_assoc. reflexivity. Qed.

Lemma region_free_cover : forall l (a n : word) lo hi,
  region_free l a n = true -> 0 < bv_unsigned n -> lo < hi ->
  (forall z, lo <= z < hi -> exists iv, In iv l /\ bv_unsigned (fst iv) <= z < bv_unsigned (fst iv) + bv_unsigned (snd iv)) ->
  bv_unsigned a + bv_unsigned n <= lo \/ hi <= bv_unsigned a.
Proof.
  intros l a n lo hi Hrf Hn Hlh Hcov.
  destruct (Z_le_gt_dec (bv_unsigned a + bv_unsigned n) lo) as [H1|H1]; [left; exact H1|].
  destruct (Z_le_gt_dec hi (bv_unsigned a)) as [H2|H2]; [right; exact H2|].
  exfalso. destruct (Hcov (Z.max lo (bv_unsigned a)) ltac:(lia)) as ([b s'] & Hin & Hz). cbn [fst snd] in Hz.
  pose proof (RefNodes.region_free_In l a n b s' Hrf Hin). lia.
Qed.

Lemma cover_down_le : forall ms hi fuel, cover_down ms hi fuel <= hi.
Proof.
  intros ms hi fuel. revert hi. induction fuel as [|f IH]; intros hi; cbn [cover_down]; [lia|].
  destruct (List.find _ ms) as [m|] eqn:Hf; [|lia].
  apply find_some in Hf as [_ Hc]. apply andb_prop in Hc as [_ Hc].
  destruct (am_base m) as [b| | | | | | |] eqn:Hb; try lia.
  destruct (am_len m) as [l| | | | | | |] eqn:Hl; try discriminate.
  apply andb_prop in Hc as [Hc1 Hc2]. apply Z.eqb_eq in Hc1. apply Z.ltb_lt in Hc2.
  specialize (IH (b mod two64)). lia.
Qed.

Lemma cover_down_nonneg : forall ms hi fuel, 0 <= hi -> 0 <= cover_down ms hi fuel.
Proof.
  intros ms hi fuel. revert hi. induction fuel as [|f IH]; intros hi Hhi; cbn [cover_down]; [lia|].
  destruct (List.find _ ms) as [m|] eqn:Hf; [|lia].
  destruct (am_base m) as [b| | | | | | |]; try lia. apply IH. apply Z.mod_pos_bound. reflexivity.
Qed.

Lemma cover_down_sound : forall E ms l hi fuel z,
  maps_match E ms l -> cover_down ms hi fuel <= z < hi ->
  exists iv, In iv l /\ bv_unsigned (fst iv) <= z < bv_unsigned (fst iv) + bv_unsigned (snd iv).
Proof.
  intros E ms l hi fuel. revert hi. induction fuel as [|f IH]; intros hi z HM Hz; cbn [cover_down] in Hz; [lia|].
  destruct (List.find _ ms) as [m|] eqn:Hf; [|lia].
  apply find_some in Hf as [Hin Hc]. apply andb_prop in Hc as [Hnf Hc]. apply negb_true_iff in Hnf.
  destruct (am_base m) as [b| | | | | | |] eqn:Hb; try lia.
  destruct (am_len m) as [l0| | | | | | |] eqn:Hl; try discriminate.
  apply andb_prop in Hc as [Hc1 Hc2]. apply Z.eqb_eq in Hc1. apply Z.ltb_lt in Hc2.
  destruct (Z_le_gt_dec (b mod two64) z) as [Hz1|Hz1].
  - exists (amap_den E m). split; [exact (maps_match_In E ms l m HM Hin Hnf)|].
    unfold amap_den. rewrite Hb, Hl. cbn [fst snd edenot]. rewrite !u_lit64. lia.
  - apply (IH (b mod two64) z HM). lia.
Qed.

Lemma map_contains_intro : forall l (lo n : word) b s,
  In (b, s) l -> bv_unsigned b <= bv_unsigned lo -> bv_unsigned lo + bv_unsigned n <= bv_unsigned b + bv_unsigned s ->
  map_contains l lo n = true.
Proof.
  intros l lo n b s Hin H1 H2. unfold map_contains. apply existsb_exists. exists (b, s). split; [exact Hin|].
  cbn [fst snd]. apply andb_true_intro. split; apply Z.leb_le; lia.
Qed.

Lemma map_has_intro : forall l (lo n : word), In (lo, n) l -> map_has l lo n = true.
Proof.
  intros l lo n Hin. unfold map_has. apply existsb_exists. exists (lo, n). split; [exact Hin|].
  cbn [fst snd]. rewrite !bv_eqb_refl. reflexivity.
Qed.

Lemma eager_used_sem : forall m,
  model_ivs_wf m ->
  eager_used m = sum_count (fun x => negb (covered (vm_noaccess (m_vmmaps m) ++ m_vm_lazy m) x)) (vm_maps (m_vmmaps m)).
Proof.
  intros m Hwf. pose proof (vm_backing_used_sem m Hwf) as H. rewrite vm_backing_used_split in H. lia.
Qed.

Lemma mat_pages_le_A_bytes : forall A m,
  MInv A m -> A_wf A -> Z.of_nat (length (m_vm_materialized m)) * page_size <= A_bytes A.
Proof.
  intros A m [N1 N2 N3 N4 N5] Hwf. apply allowed_pages_bound; assumption.
Qed.

Lemma vm_backing_used_le : forall A m,
  MInv A m -> A_wf A -> vm_backing_used m <= eager_used m + A_bytes A.
Proof.
  intros A m HM Hwf. rewrite vm_backing_used_split. pose proof (mat_pages_le_A_bytes A m HM Hwf). lia.
Qed.

Lemma vm_backing_used_limit : forall A m,
  MInv A m -> A_wf A -> vm_backing_used m <= vm_limit (m_vmmaps m).
Proof.
  intros A m HM Hwf. pose proof (vm_backing_used_le A m HM Hwf). pose proof (minv_budget _ _ HM). lia.
Qed.

Lemma sum_count_negb_covered_mono : forall C C' l,
  (forall x, covered C x = true -> covered C' x = true) ->
  sum_count (fun x => negb (covered C' x)) l <= sum_count (fun x => negb (covered C x)) l.
Proof.
  intros C C' l H. apply sum_count_mono. intros x Hx. apply negb_true_iff in Hx. apply negb_true_iff.
  destruct (covered C x) eqn:E; [|reflexivity]. rewrite (H x E) in Hx. discriminate.
Qed.

Lemma iv_subtract_pieces : forall a sz lo hi q,
  iv_wf (a, sz) -> In q (iv_subtract a sz lo hi) ->
  bv_unsigned a <= bv_unsigned (fst q) /\ bv_unsigned (fst q) + bv_unsigned (snd q) <= bv_unsigned a + bv_unsigned sz
  /\ (bv_unsigned (fst q) + bv_unsigned (snd q) <= lo \/ hi <= bv_unsigned (fst q)).
Proof.
  intros a sz lo hi q Hwf Hin. unfold iv_wf, B, S in Hwf. cbn [fst snd] in Hwf.
  pose proof (u64_range a) as Ra. pose proof (u64_range sz) as Rs.
  unfold iv_subtract in Hin. apply in_app_iff in Hin as [Hin|Hin].
  - destruct (bv_unsigned a <? lo) eqn:El; [|destruct Hin]. apply Z.ltb_lt in El.
    destruct Hin as [<-|[]]. cbn [fst snd]. rewrite u64_lit by lia. lia.
  - destruct (hi <? bv_unsigned a + bv_unsigned sz) eqn:Er; [|destruct Hin]. apply Z.ltb_lt in Er.
    destruct Hin as [<-|[]]. cbn [fst snd]. rewrite !u64_lit by lia. lia.
Qed.

Lemma maps_subtract_pieces : forall l lo hi q,
  ivs_wf l -> In q (maps_subtract l lo hi) ->
  exists r, In r l /\ bv_unsigned (fst r) <= bv_unsigned (fst q)
            /\ bv_unsigned (fst q) + bv_unsigned (snd q) <= bv_unsigned (fst r) + bv_unsigned (snd r)
            /\ (bv_unsigned (fst q) + bv_unsigned (snd q) <= lo \/ hi <= bv_unsigned (fst q)).
Proof.
  induction l as [|[a sz] l IH]; intros lo hi q Hwf Hin; [destruct Hin|].
  apply ivs_wf_cons_inv in Hwf as [Ha Hl]. cbn [maps_subtract] in Hin. apply in_app_iff in Hin as [Hin|Hin].
  - exists (a, sz). split; [left; reflexivity|]. cbn [fst snd]. exact (iv_subtract_pieces a sz lo hi q Ha Hin).
  - destruct (IH lo hi q Hl Hin) as (r & Hr & H). exists r. split; [right; exact Hr | exact H].
Qed.

Lemma iv_subtract_contains : forall a sz lo hi (qb qe : Z),
  iv_wf (a, sz) -> bv_unsigned a <= qb -> qb < qe -> qe <= bv_unsigned a + bv_unsigned sz ->
  (qe <= lo \/ hi <= qb) ->
  exists e', In e' (iv_subtract a sz lo hi) /\ bv_unsigned (fst e') <= qb /\ qe <= bv_unsigned (fst e') + bv_unsigned (snd e').
Proof.
  intros a sz lo hi qb qe Hwf H1 H2 H3 H4. unfold iv_wf, B, S in Hwf. cbn [fst snd] in Hwf.
  pose proof (u64_range a) as Ra. pose proof (u64_range sz) as Rs.
  unfold iv_subtract. destruct H4 as [H4|H4].
  - assert (El : (bv_unsigned a <? lo) = true) by (apply Z.ltb_lt; lia). rewrite El.
    exists (a, Z_to_bv 64 (Z.min (bv_unsigned sz) (lo - bv_unsigned a))). split; [apply in_app_iff; left; left; reflexivity|].
    cbn [fst snd]. rewrite u64_lit by lia. lia.
  - assert (Er : (hi <? bv_unsigned a + bv_unsigned sz) = true) by (apply Z.ltb_lt; lia). rewrite Er.
    exists (Z_to_bv 64 (Z.max (bv_unsigned a) hi), Z_to_bv 64 (bv_unsigned a + bv_unsigned sz - Z.max (bv_unsigned a) hi)).
    split; [apply in_app_iff; right; left; reflexivity|]. cbn [fst snd]. rewrite !u64_lit by lia. lia.
Qed.

Lemma maps_subtract_contains : forall l lo hi (e : word * word) (qb qe : Z),
  ivs_wf l -> In e l -> bv_unsigned (fst e) <= qb -> qb < qe -> qe <= bv_unsigned (fst e) + bv_unsigned (snd e) ->
  (qe <= lo \/ hi <= qb) ->
  exists e', In e' (maps_subtract l lo hi) /\ bv_unsigned (fst e') <= qb /\ qe <= bv_unsigned (fst e') + bv_unsigned (snd e').
Proof.
  induction l as [|[a sz] l IH]; intros lo hi e qb qe Hwf Hin H1 H2 H3 H4; [destruct Hin|].
  apply ivs_wf_cons_inv in Hwf as [Ha Hl]. cbn [maps_subtract].
  destruct Hin as [<-|Hin].
  - destruct (iv_subtract_contains a sz lo hi qb qe Ha H1 H2 H3 H4) as (e' & He' & E1 & E2).
    exists e'. split; [apply in_app_iff; left; exact He' | lia].
  - destruct (IH lo hi e qb qe Hl Hin H1 H2 H3 H4) as (e' & He' & E1 & E2).
    exists e'. split; [apply in_app_iff; right; exact He' | lia].
Qed.

Lemma page_in_ranges_lo : forall (a : word) l lo hi,
  Forall (fun iv => lo <= bv_unsigned (fst iv) /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= hi) l ->
  page_in_ranges (page_base a) l = true -> lo <= bv_unsigned a.
Proof.
  intros a l lo hi H1 H2.
  exact (proj1 (APS.page_in_ranges_bounds (fun _ => None) (fun _ _ _ => None) (fun _ _ _ => None) (fun _ _ _ => None) O a l lo hi H1 H2)).
Qed.

Lemma lazy_in_maps_of : forall model model',
  lazy_in_maps model ->
  (forall e, In e (vm_maps (m_vmmaps model)) -> In e (vm_maps (m_vmmaps model'))) ->
  (forall iv, In iv (m_vm_lazy model') -> 0 < bv_unsigned (snd iv) ->
     (exists r, In r (m_vm_lazy model) /\ bv_unsigned (fst r) <= bv_unsigned (fst iv)
                /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= bv_unsigned (fst r) + bv_unsigned (snd r))
     \/ (exists e, In e (vm_maps (m_vmmaps model')) /\ bv_unsigned (fst e) <= bv_unsigned (fst iv)
                /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= bv_unsigned (fst e) + bv_unsigned (snd e))) ->
  lazy_in_maps model'.
Proof.
  intros model model' HL Hm Hz iv Hin Hpos.
  destruct (Hz iv Hin Hpos) as [(r & Hr & R1 & R2) | He]; [|exact He].
  destruct (HL r Hr ltac:(lia)) as (e & He & E1 & E2). exists e. split; [apply Hm; exact He | lia].
Qed.

Lemma iv_subtract_aligned : forall a sz lo hi q,
  iv_wf (a, sz) -> bv_unsigned a mod 4096 = 0 -> bv_unsigned sz mod 4096 = 0 -> lo mod 4096 = 0 -> hi mod 4096 = 0 ->
  In q (iv_subtract a sz lo hi) -> bv_unsigned (fst q) mod 4096 = 0 /\ bv_unsigned (snd q) mod 4096 = 0.
Proof.
  intros a sz lo hi q Hwf Ha Hs Hlo Hhi Hin. unfold iv_wf, B, S in Hwf. cbn [fst snd] in Hwf.
  pose proof (u64_range a) as Ra. pose proof (u64_range sz) as Rs.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
  unfold iv_subtract in Hin. apply in_app_iff in Hin as [Hin|Hin].
  - destruct (bv_unsigned a <? lo) eqn:El; [|destruct Hin]. apply Z.ltb_lt in El.
    destruct Hin as [<-|[]]. cbn [fst snd]. rewrite u64_lit by lia. split; [exact Ha|]. lia.
  - destruct (hi <? bv_unsigned a + bv_unsigned sz) eqn:Er; [|destruct Hin]. apply Z.ltb_lt in Er.
    destruct Hin as [<-|[]]. cbn [fst snd]. rewrite !u64_lit by lia. split; lia.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma maps_subtract_aligned : forall l lo hi,
  ivs_wf l -> Forall (fun iv => bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0) l ->
  lo mod 4096 = 0 -> hi mod 4096 = 0 ->
  Forall (fun iv => bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0) (maps_subtract l lo hi).
Proof.
  induction l as [|[a sz] l IH]; intros lo hi Hwf Hal Hlo Hhi; [constructor|].
  apply ivs_wf_cons_inv in Hwf as [Ha Hl]. apply Forall_cons_iff in Hal as [Hh Ht]. cbn [maps_subtract].
  apply Forall_app. split; [|exact (IH lo hi Hl Ht Hlo Hhi)].
  apply Forall_forall. intros q Hq. destruct Hh as [H1 H2]. exact (iv_subtract_aligned a sz lo hi q Ha H1 H2 Hlo Hhi Hq).
Qed.

Lemma iv_subtract_pos : forall a sz lo hi q,
  iv_wf (a, sz) -> 0 < bv_unsigned sz -> In q (iv_subtract a sz lo hi) -> 0 < bv_unsigned (snd q).
Proof.
  intros a sz lo hi q Hwf Hs Hin. unfold iv_wf, B, S in Hwf. cbn [fst snd] in Hwf.
  pose proof (u64_range a) as Ra. pose proof (u64_range sz) as Rs.
  unfold iv_subtract in Hin. apply in_app_iff in Hin as [Hin|Hin].
  - destruct (bv_unsigned a <? lo) eqn:El; [|destruct Hin]. apply Z.ltb_lt in El.
    destruct Hin as [<-|[]]. cbn [fst snd]. rewrite u64_lit by lia. lia.
  - destruct (hi <? bv_unsigned a + bv_unsigned sz) eqn:Er; [|destruct Hin]. apply Z.ltb_lt in Er.
    destruct Hin as [<-|[]]. cbn [fst snd]. rewrite !u64_lit by lia. lia.
Qed.

Lemma maps_subtract_aligned_pos : forall l lo hi,
  ivs_wf l -> Forall (fun iv => bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0 /\ 0 < bv_unsigned (snd iv)) l ->
  lo mod 4096 = 0 -> hi mod 4096 = 0 ->
  Forall (fun iv => bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0 /\ 0 < bv_unsigned (snd iv)) (maps_subtract l lo hi).
Proof.
  induction l as [|[a sz] l IH]; intros lo hi Hwf Hal Hlo Hhi; [constructor|].
  apply ivs_wf_cons_inv in Hwf as [Ha Hl]. apply Forall_cons_iff in Hal as [Hh Ht]. cbn [maps_subtract].
  apply Forall_app. split; [|exact (IH lo hi Hl Ht Hlo Hhi)].
  apply Forall_forall. intros q Hq. destruct Hh as (H1 & H2 & H3). cbn [fst snd] in H1, H2, H3.
  destruct (iv_subtract_aligned a sz lo hi q Ha H1 H2 Hlo Hhi Hq) as [Q1 Q2].
  split; [exact Q1|]. split; [exact Q2|]. exact (iv_subtract_pos a sz lo hi q Ha H3 Hq).
Qed.

Lemma iv_subtract_disjoint : forall (a sz : word) lo hi,
  lo < hi -> 0 < bv_unsigned sz -> (bv_unsigned a + bv_unsigned sz <= lo \/ hi <= bv_unsigned a) ->
  iv_subtract a sz lo hi = [(a, sz)].
Proof.
  intros a sz lo hi Hlh Hsz Hd. pose proof (u64_range a) as Ra. pose proof (u64_range sz) as Rs. unfold iv_subtract.
  destruct Hd as [Hd|Hd].
  - destruct (Z.ltb_spec (bv_unsigned a) lo) as [El|El]; [|exfalso; lia].
    rewrite Z.min_l by lia. rewrite Z_to_bv_bv_unsigned.
    destruct (Z.ltb_spec hi (bv_unsigned a + bv_unsigned sz)); [exfalso; lia | reflexivity].
  - destruct (Z.ltb_spec (bv_unsigned a) lo) as [El|El]; [exfalso; lia|].
    destruct (Z.ltb_spec hi (bv_unsigned a + bv_unsigned sz)) as [Er|Er]; [|exfalso; lia].
    cbn [app]. rewrite Z.max_l by lia. replace (bv_unsigned a + bv_unsigned sz - bv_unsigned a) with (bv_unsigned sz) by lia.
    rewrite !Z_to_bv_bv_unsigned. reflexivity.
Qed.

Lemma maps_subtract_keeps : forall l (b s : word) lo hi,
  lo < hi -> 0 < bv_unsigned s -> In (b, s) l ->
  (bv_unsigned b + bv_unsigned s <= lo \/ hi <= bv_unsigned b) ->
  In (b, s) (maps_subtract l lo hi).
Proof.
  induction l as [|[a sz] l IH]; intros b s lo hi Hlh Hs Hin Hd; [destruct Hin|].
  cbn [maps_subtract]. apply in_app_iff. destruct Hin as [Heq|Hin].
  - injection Heq as -> ->. left. rewrite (iv_subtract_disjoint b s lo hi Hlh Hs Hd). left. reflexivity.
  - right. apply IH; assumption.
Qed.

Lemma page_in_ranges_cons : forall p iv l,
  page_in_ranges p (iv :: l)
  = (((bv_unsigned (fst iv) <=? bv_unsigned p) && (bv_unsigned p + page_size <=? bv_unsigned (fst iv) + bv_unsigned (snd iv)))
     || page_in_ranges p l)%bool.
Proof. reflexivity. Qed.

Lemma page_in_ranges_app : forall p l1 l2,
  page_in_ranges p (l1 ++ l2) = (page_in_ranges p l1 || page_in_ranges p l2)%bool.
Proof. intros. unfold page_in_ranges. apply existsb_app. Qed.

Lemma page_in_ranges_true : forall p l,
  page_in_ranges p l = true <->
  exists iv, In iv l /\ bv_unsigned (fst iv) <= bv_unsigned p /\ bv_unsigned p + page_size <= bv_unsigned (fst iv) + bv_unsigned (snd iv).
Proof.
  intros p l. unfold page_in_ranges. rewrite existsb_exists. split.
  - intros [iv [Hin Hb]]. apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2. eauto.
  - intros (iv & Hin & H1 & H2). exists iv. split; [exact Hin|]. apply andb_true_intro. split; apply Z.leb_le; lia.
Qed.

Lemma page_in_ranges_false : forall p l,
  page_in_ranges p l = false <->
  forall iv, In iv l -> ~ (bv_unsigned (fst iv) <= bv_unsigned p /\ bv_unsigned p + page_size <= bv_unsigned (fst iv) + bv_unsigned (snd iv)).
Proof.
  intros p l. split.
  - intros H iv Hin Hc. assert (T : page_in_ranges p l = true) by (apply (proj2 (page_in_ranges_true p l)); exists iv; tauto). congruence.
  - intros H. destruct (page_in_ranges p l) eqn:E; [|reflexivity]. exfalso.
    apply page_in_ranges_true in E as (iv & Hin & H1 & H2). exact (H iv Hin (conj H1 H2)).
Qed.

Lemma page_in_ranges_covers : forall p l z,
  page_in_ranges p l = true -> bv_unsigned p <= z < bv_unsigned p + page_size -> in_ivs z l = true.
Proof.
  intros p l z Hp Hz. apply page_in_ranges_true in Hp as (iv & Hin & H1 & H2).
  apply (proj2 (in_ivs_true' z l)). exists iv. split; [exact Hin | lia].
Qed.

Lemma page_in_ranges_subtract_out : forall (p : word) l lo hi,
  ivs_wf l -> lo <= hi ->
  (bv_unsigned p + page_size <= lo \/ hi <= bv_unsigned p) ->
  page_in_ranges p (maps_subtract l lo hi) = page_in_ranges p l.
Proof.
  ltac2:(KReplay.run1z (kr_t_AsanNodesMmLib ()) [] "#+9bp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000g000Sg0011S10Q!s%1g001VS11O1O1S12O!s/$O1S13O1S14O1S15g002;S16g002[S17Q15Q15O2S18O1S19g003;S1:Q1:g003YS1;f2O1g0054S1<f2f1O2S1=g005PS1>Q1<g005jS1?g006GS1@Q14f!sx$Ag0071S1BO2f3O2Q1<f2Q1AO2O2g007iS1Cf6!t&$9AS1D!sq%9\S1EQ!sl%6O2S1F!sT$::S1GQ1Fg00:Vg00;3S1H!um$!uZ&IQ1HQ!u`%JO2S1K!t5&;QQ18Q19Q1;f0!t;$<3S1Lg00<MS1Mg00<mS1Nf9g00=jS1Of1f7f6O!u#$Nf9f1O2O3i203HwfpB1120i211lpB0121Q1;g00>fS1PQ!v`%Q!t2$?FS1RQ1MQ1Nf8Q1QO2O2!sX$0!t\$!w=&!te,Q1L!sT&;Q!tQ$9f8!tQ';!tQ%!tJ%!t?%?`S1SQ18!wU$3!se/<Q1OQ!sB%3f2O3S1Tf:f9!sr'<Q1T!ss,pB1000!s2$1f0!tb=>!tb%<f;!sn'>!tb2!tA%g00@@S1U!sp%!tO$4!to%g00@`Q!s@+4f3O4S1Vf2f0O3Q1Dg00BDS1WQ1VO1Q!z2%O2Q1DQ1W!s],5f4O4!sF%!uk0A!uk+!sR,6f5O4f4O3S1Xf?f>!u0'AQ1XO2O3f0!t%07f6!t%'!zQ%C^S1YQ!y7$D<S1ZQ1NfDg00DYS1[f9f8fBfAO4S1\O2S1]!sE$Q1Of7!s>$3S1^O2S1_O2!tr$LQ1Mf0Q1NfE!tw3:f9O4S1`!x_%O3i221b!yB$2Q!tP$Q1Zg00ESS1ag00F1S1b!|-%g00FNS1c!x#'!sx'9f8O4S1dO3O2S1e!|[&DO2S1fO2Q1bQ1?Q1fQ1BO2!s1$e!sv,kS1g!sv'!sg$!s$%S1h!uX$f7O2S1i!uL-Q!v9%EQ1[f:f9fCfBO4O2S1j!s=&Of8!s;$!sr$f0O3!uR1i!sp1jf0O2!s0$aQ!u^'Q!uY,`!uJ%k!uJ&EO2S1l!uJ,l!uJ,!sI&Q!uE,`!uE,!ti$f8!s3$!t^&g00GHS1m!tW$!tZ%]O1!s-$hO1!tv$iQ!sE,M!|J%!sF$ZQ1]Q1hQ!~P&!sD,!sJ+O2Q1Cf9O1!{8$<Q!#58'9O2S1nO2Q1GQ1nQ!#4d$S1o!sU+o!xr+Q1NfF!s1$9g00GeS1p!sk&;O2S1q!xO%r!yu3;g00HBS1s!xO%HhS1t!s^&:O2S1ug00IES1vfDQ1q!v?&4Q1QO3Q1Qn010!s#$20100S1w!vZ%!tV&Q1pfC!w4$qQ1uO2S1xO2!tO2Q!tH'IbS1yQ1qfCO2S1zO2!s@%Q1vQ1xQ1z!tGA{!w}%!|Y-!y6,f<O2S1|!s3&GO2S1}!y&,}!y&,|!uX,!xd,J?S1~Q!v^%g00JaS20!wU$!s8$Q1<!v7&Q1rO3Q1pQ1|fE!tZ%!sO&!tE$=O2S21fF!sY%FQ21O2!|00J!vR%f1!wh3?!v#'!w^'>O2S22Q1vfH!s8&?O2S23!wcA!w`%J!w`,GQ1?Q23Q22O2S24O2S25!wc8Q1yQ23!vW$26!w^/24Q26!tBAO2!wP&23!tz&JO2S27!wF+27!wF%24!w>%f1Q1GQ22fGO2Q1~fG!s@$S28!vl%!s6&Q1<Q2!x:$Q25O3S2!uH$H!x4$!t4$@O2S2:Q!v3%S2;!wU+fI!sK,AO2S2<Q2:O2S2!wg$>!t#$=fIO2S2?!wf0N!w^3C!w^3BO2S2@Q1vfL!s8&CO2S2!t4$!sB$!s5$D!vK&O2S2E!t#&!xg8!wC-AfKO2S2FO2S2G!{~-?Q2AQ2!ub$HQ!sE%!u0$J!t2&S2K!wZ6S2L!w],A!ty&NO2S2MO2S2N!w`'M!w`$S2OQ2H!ve%P!wf&fJ!sG$@Q2<O2S2QO2S2RQ1YQ1:Q2CQ1:!vX-!#7Q'f!t8&OO2S2SO2S2T!t8'SQ!#C3%!s%23!#Ez&!#F$%2UO2S2V!#:>$f!yu$!}K$KES2WO2S2X!#8i3!vb'1ffLO2S2Y!u@%ZQ2S!zB%!su%2Z!sW1!v{$1fQ!x+%[Q2YO2S2\!sc%]!tG%Q2W!{G'!uA%2VQ2[!sI%^O3i231zpB0123!v9'F!v96!sa+!#<c%t!wZ$vfMQ1f!sr%_!t=%S2`!t@$S2a!u\+f0!u>1f0Q!tl0S2bO2Q2^!#4~%!tW+I!tW0!sw-Q2Y!sx$S2c!v;-Y!w2'!s{&d!s{5M!uB$!yR-!wr%e!zc'C!u;'f!#7L'Q1Zf0!u|'!t=0Q!w0%O2S2g!w+'!t>+!#>Y'!t~%FQ2M!ux&!t;%FQ2I!sd'h!t;/Q2`f0!sp2!~O%e!y2%iQ1<fK!sv$S2j!s^/Q2g!s_&fH!sX$Vf!sK$kg00KeS2lQ1l!{E&PO2S2mO2S2nQ20Q1<Q1lQ2mO2Q1GQ2mQ!#?v'!s<%O3S2o!zn+f!}z$!#=O&!|f$qO2S2r!#4n&<Q1}!sD&RO2S2sO2S2t!t%$sQ1}O2S2u!yx-af1!wX&!sZ%TO2S2v!wb&w!s>,IO2S2x!#4y+HO2S2yQ1vfRQ2x!vl'zO2S2{O2S2|!|s'yQ2x!tv%}Q2v!wN&!t#$2}!#4Q&xQ2yO2S2~Q2}!so$30O2S31!xE$!tq'2wQ2~O2S3!sG$3O3S34f1!w2$y!tc&SO2S35O2S36Q2l!sX$zO2S37!v8&!s7&!v'$zQ2wO2Q2{O3S38!uz0UO2S39!uz%3:Q!#9z%tQ2xQ1vfSQ27!uf%O2S3;!w>-!sf'VO2S3<!sf&=!s>,KO2S3>!sp$7Q1vfTQ3>!sn'?O2S3@Q1GQ3?Q3=O2S3A!wm/g00LGS3Bf1O2S3C!v|,!t%%MO2S3D!u0%!#DI&XO2S3FO2S3G!uU&3F!tc&H!s4$E!wF&3D!sX&LO2S3IO2S3JQ3E!u[,K!#4r$3BQ1bQ3HQ3JO2S3!sT$MO3S3N!wN%!u_+WO2S3O!t:&P!t1$IQ1tQ3>Q1vfUQ3!}5'3QO2S3RQ2lQ3EQ!t{%S!vm&!s7&!v1$F!t]$Q3GO3S3T!yn'MfVO2!tA&YO2S3!t>$V!wX-yQ2S!t\%W!sN&ZO2S3!v8$Y!t$$XQ3!sF$Z!w3/Q3BQ3BO2S3[!|05\O2S3\!uS&]!s>$yQ2q!tP%^!{9'q!}r$S3_Q3^!ua%`O2S3aO2S3b!vm0]Q3_O2S3cO2S3dO3S3e!vm&yQ2m!x4%!#;`&[O2S3gO2S3h!vR$]Q!s}%i!vR'!s7%!uP$`Q3]O2Q3aO3S3j!u90]O2!u6&k!u6's!v8%l!u6'sQ2qO2S3mQ3l!ws'n!{R6^!sq+o!sq&35!tu%p!yt'5Q2sO2S3qQ3p!so%rO2S3s!tt$rQ3oO2S3t!wF,3[Q3C!vA/!t;+!ub$u!t>&!t'%9Q2vO2S3wO2S3xO2S3yO3S3z!zP2!w$${!s`&|!uk'v!x;%!#46'vQ!#3D$~Q3!#46$40O2S41!w2$vQ!t3$42!w2'!s7%!u<$wQ3vO2Q3xO3S43!u&0aO2S44!tH$!u#$<Q39!t&%5!vm6b!vm'46!sT$OQ3<O2S47O2S48Q1GQ47Q46O2S49!vP1[O2S4:Q3C!#B`$!sz-c!sz+;!sz$FQ3OO2S4!t#$=!#Q'%!{U$4>!sz&4:Q3[O3ei242H!#;Q$4!#Zp$GQ4<Q4;O2S4?g00LgS4@!s[&3BQ2WO3S4Ag00MFS4BQ3U!uv%CQ1>Q1D!vJ$!s9$!sY$:!yE$!sI&Dfa!#YX$DQ1<faQ3U!sL+4DQ3U!#T&$S4E!s[$XfbO2S4F!#bD$MhS4!~&$1vfdQ!|/$4HO2S4I!tF-XQ4H!tG,t!s7'S4JQ3X!tI,Q4HQ3X!tJ,JQ4H!tJ'K!s^$gQ1vfeQ3!#Cr$4L!tR%NJQ1IQ1JO2S4MQ1GQ1EQ1IO2Q!#T\%J!yA%1EQ1KO2!#U5-S4N!sK'IO2S4Og0!z5$Pg00ON!s|%f1O3pB0000i252Ha!wY$5S4QQ4OQ4P!sf'!t$/!sF$Rp-0!uf$!s%+Pg00P2S4SO1Q16Q4SO1g00P^S4T!u?%Q<S4UQ1:f!uT$Vf1Q!s@$Q!s;%3O2S4Wf4!s5&4O2S4XO4O4S4Yg00QZS4ZQ1:!s{$R8S4[g00R\S4\!s;'SGS4]g00SfS4^Q4^g00TFS4_g00TfS4`Q!sQ&Q4]Q!sG$Q!sB$UJS4a!to%V5S4b!s1&XS4c!uM$1O2S4dQ!s4&!#fT%2S4eO3S4fg00W;S4gQ!s_$!sL%g00WbS4h!#g&+O2S4ig00XGS4jQ1:!|D&kO3S4lO4g00XjS4mO7S4ng00YJS4oQ4^O1Q4[!u,7Q!uD9Q!u?$Q4lg00YlS4p!td/Q4hQ4h!t_-qg00ZSS4r!sC$fQ4qO3O3S4sO4Q4mO7Q!tR&g00[6S4t!t@7f6O6S4uO8O8g00[Z!sJ,_O2S4vg00\<f0f2Q!~`'g00\nf0f2O2Q3BO3dg00]Z!vz$Ef1O3O4S4wi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!zz$9i2:4__x!#iK$:i2;4__x!#3q$;i2<4__x4!s4$<i2=4__p!s^%=!{74GQ1?f0f!vK$xQ1?f!#5D&y!}3&?f3!s8&zQ1?f!#Nz%f1!{G%{f4!}~%|O2f6!}N/!|R$9!s+$:!s+$;!s+$<!s+$=S4}f0g00^9S4~f5!#6j%kO2S50Q3{Q3uf7f;O7S51i2>7__arith!v$$>i2?6__sat6!s6$?i2@!s6%7!s6$@i2A2z5!s2$Ai2B2H!s2%Bi2C2z4!s2$Ci2D2H!s2%DO2S52!#7a+!#<#$2WO2S53O3e!#7f+n2112122!#UD%11000!s'$i2E2b0!st$E!s+$2i2F2H!wd%Ff0O1S54Q1GQ40Q3|O2S55Q42Q43Q!#:e'48Q!#:2153O2S56Q3CO3S57f1Q4=!yx+Q56!#9Z$!tl,S58Q4?Q4@Q4AQ4CQ4EQ4F!{]$IQ4KQ4!#77$MQ4NQ4QQ4Rp-0!x|4!s%%SQ4Sg00^VS59g00_BS5!#t?%_kS5;!s1%`TS5<Q!s%-g00a3S5=O1O1S5>O1S5?O1S5@O1S5AO2S5BQ!sn'aRS5C!s1%b!sv&b\!#3|&5DQ!t3$Q5@O2S5EO3S5F!sa%!s?'?O2S5G!s:1<Q!tJ$2S5H!s9'=O2S5IO3S5JO3S5KO3S5LO3g00c:S5MO2!ub%Q59Q5LQ!s7%PQ4SO1O3O3!#8/&!#7h&!s+%Wf6!#7d%5O2S5NO4!#82+Xf2!sB&6O2S5OO4S5PO4Q!#7{%!#5?9g00cfS5Q!sB:dJS5R!#5`8!#4]88O6S5S!#6=Aqg00dnS5T!#8C&2O2S5U!#5m%S5VO7S5WQ!tH;!t&?5UQ4pQ4d!sr+X!tZCQ5T!sV/YO7O7S5ZQ!#8o_q!tT$i!s|+[!sualQ!#9a+!#;p,!#9d-5\O3S5]!t@+^!t@g!#:u&!|''_!t,+`!t,`5_Q4pQ!x`-a!su,!yn99O6S5bO8S5cO8S5dO8O8O8Q4vQ4w!#:c$!#:W$!#:N$!#:F$!#:>$!#:6$!#:-&G4__x5!s4$Gi2H4__x6!s4$H!#:B$i2I4__p!#6<$I!#4U<>Q1Df6!#E@$f5f2!#G#,2!#tu$!s@&0O3S5eO2O2Q1<f6f4!#:y'5!#:y$5fQ1?f2!}l%gO2S5h!sG&6!sG&if4O2S5jQ1<f5!sN%kf<!#;61!s+5!#;H<G!s+$H!#;T$!s+$If0Q4~Q1GQ3ufhO2S5lf5f3Q50fhfiQ3uf6f?fCfKffO=!#;P$!#;F$!#;<$!#;6$!#;0$!#;&$!#:|&!#9$+53O3S5m!#:qF!#:k-!#:e+!sU/1!sU;i2J2H!#?V$J!#Le&3gQ3fO2S5nQ3iQ3jQ!#Rm'3sQ!#Qu11aQ2Wf!{S$oO2Q3yO3S5pf1Q41!#;|D!sc$!#NN$5qO2S5r!#O;&!#<+/r!#<+2Q4?Q!#>D'5rQ!#>9J!vF9S5sQ!#=zF!t|%!#?R$tO2S5u!#>,%v!u#3u!#>,4w!#>,RQ!#>&9Q59!#<9&B!#<B0>O2S5xQ!#<,$yO3Q5MO2S5z!#;m+!#;k15P!#;T'5Nf3g00eUS5{Q1:O1O4S5|O4S5}!#;WAQ4n!#51B!#6Zbd!#8k1~!#6J`UQ4gQ4f!su'60!u6D!#7cC!#76,5S!#6i$!#6oX!#6g$!#6_-!xy:GQ!#Ix$!#Ye$S61!#5}$!#5s$1f6O2O2S6!$8V$f6O2Q1Gf6Q1?f3!#I{$!#61%8!se$!sG%<f7f8O2S63!#6'E!#61Of0Q4~!#5t,!#JQ%CfGfM!#5y\u!#5y$64!#5y~!sU'J!sU%00!#6PEK2H0!s[$K!#6P'QQ3PO2S65Q3SQ3TQ!#f9'3YQ!#eg-53Q3bO2Q3dO3S66f1Q3h!#7'A53!#az$3y!#68$!#6vB53!#_$$67!#6k667!#6k?67!#6ka!#6hD53!#Md$68!tn/!#_`&!#8~$3S69!#6FW!#5`$!#5^+Y!#54C!#C|E!#3Q+:!#5?`sQ4gQ4l!#X=1Q!#Wu$!#3QW!#3E4<Q4yQ4x!#`1$4|Q4z!#UcQ6;Q51!tI$!}fJS6<!yT'8!ys7!#el$2WO2S6=!sP,!y~a!~8RS6>Q!#@}C53Q!#@s+6?!|{J5qO2S6@!#>j$6A!{6+!{$L!#>KHC!s+$D!#Sg,AO1S6BO2S6!tH$D!sP'EQ5HO3S6E!#>a%!sq3!sP0!ua$F!sP+!#Sw5!#>`D!#S48!#QeW4e!|1$rQ!#M'%dO3S6G!}6+H!#>9A\Q5TQ4e!sV+IO7S6J!tX;!#TFB!su%!tM-KO7S6LO7S6M!~gC!#31a5]!#31/S6N!#@1C!#AlC!#A?,!#P>&!#@QiB!#P&DQ1Gf1Q1v!#Ot$S6OO2S6P!|W$:f5f1O3O2S6Q!#PT/Q6OO3S6R!#@z$S!#A6%4{O2S6T!#d\%2f7O2S6UQ5i!#@r$3!s7%VQ1Gf7Q1?f4f5!#AG,!$%B$f7!sS%8f9O2S6Wf>!#AGI!#AMO!s+$!#PX&<Q1vfiQ3uO2Q3!u9$X!#Ah24!#Aj/?!#7&N!#6U&@Q3[O3S6Y!#7&1!#6w+@!#6w2S6Z!#=zwtO2S6[!#=z,!#8u+[!#8u6!tq,[!#OWb6\!#D#v!sU$K!#9sKi2L1!|/%L!#DU'5!$2<$6]Q37Q38Q!$0B'3@Q!$/K-5oQ!$-$&2WQ3LO2S6^O3S6_f1Q3R!#E;BqQ!$&w&2WQ3cO2S6`O3S6a!#EFGq!$$B'2WQ3xO2S6bO3S6c!#;WGq!#ET%dQ5oO3S6e!#;W'!#j$f!#R|6F!#:d%f!#;636f!#gnIXf2Q!#Rw+6g!#S>/Q5OO4O4S6h!#;OCZ!#8ed!#dI,!#`dZ!s+$!#7HS!#`L,3O3S6iO2S6j!#`R%3f0O2Q!#`F%6T!#P[$6O2S6k!#6W%7!#Q_%lf5!#6Z$6!#7/$m!#`$x5lf5!#6<06f7f?!#P|TS6n!#3~&dQ5qO3S6o!#M4;dQ5t!#6;1p!#6;tq!#M7%q!|Q$!#6;%!#5t'q!tt$!#6;;q!tq3!#6;Sr!#6;Q!#H#E!u@$2Q6b!#QyIq!#G|%s!ux8s!uxAs!uxb!whItO2S6t!tn8t!tnAt!tnb!#LiSu!#:}QQ!#WmDt!#9X$!#9M$v!#9MGt!#9M$!#9B$w!xuHt!#9B%x!#9B%y!w0&!}h+x!}h&z!}h<x!}h5{!x~ut!}h&|!x~8|!x~A|!}hd}!}hut!}hRt!}h&~!ux8~!uxA~!}h~!}h&!}'$2S70!tn770!tn@70!}h~!}h77!#Egw!sU$Lf!#cnLM4Hout!s]$M!v3$1<fL!$X@$72Q2nQ2oQ!$St'2tQ2uQ34f1Q36!#F]83N!#F<=3e!#3L=3zf1Q54!xV<57f1Q!$0Ak!#EB,6F!#Y975BQ!#Y''S73!#E7=!#q:1!$,h%7O2O4O4S74!#YRY!#W{=bQ6KO7!#b=-!#E?C!sH;^!#q?c!#r6-75!#puM!$%,9:O6S76O8O8S77!#GDdi2N4__x7!s4$N!s+$!#GRC:Q1>Q!#WP$7Q!#WC$!#G5$!#Fv$Q5iQ6UO2Q6mQ6mf=!#F{iN!#G%46X!$#y/!#VA%!$#|&!#F}$!#V=J!$#n~B!#9sI5pf1Q!#}B=5vf1Q!#|WT!#P\HG!#PS$78!~N9EQ78!#dS`!#aiD!|}E!|P-5cO8S79!#P,nS7:!vM<6SQ62Q5kQ5kf;!#O0jS7;!{0+!{-4!{+%<!{+P!#xy~!#xyV!sU$!#Gy@66f1Q!#n[=!#nE?!#n+Y!#YVQGQ5xO3S7<!#mf9!sP0H!{}$!|6<!#Y:E!#mc9W!#;7=!$?K$!#kY~1:Q4iQ4gQ4q!#wd3!#kVC!#:H&!}ami2O4__p!$P2$O!xD@>Q6j!#:J$!#Z\,G!#Z<$Q6VQ63Q63!#ivK!~>P!s+$O!#iv&fhQ3uO2S7=!#Z[;G!#ioU!#ia0!#iBT!#gR~!#gRK!sU$!#gM$!#gB:!#fy?!#fX?!#f7?!#evY!#G`Bz!#3'<EQ5J!#3'@!#G<[!#3$96HQ5bO7!sE;76!#GXI!#f;O!#={f!#GM[;O6O!$9\n!#GA0!#3{D!#xC&6P!#vh$Df8!#GQ&!#gc$8!$9I%Q6l!$9k$8!sC%3Q63f?!#4;oN!#4A:6XQ1LQ1:f3Q3{O3!#Gs67!#Gu'!#41$!#4CK!#gi/!#gJT!#eZT!#`sl!#`]?!#`G?!#`-&!#Hlt!$-{'BO3S7>Q7<O3S7?!$-]8CQ7?!#?jx!$-OVdQ4g!$TH,7@Q5V!#4:<5S!#@[k!$Xrb!#@}$!$Zg'7A!#@^+9O!$+j~!$+j70f3O2Q6i!#3T$6!#@[,6kQ1Gf7!sF%3Q63!#SzE!#3FN!#Sz/7=!#@H>!#SzP!#i+0!#heT!#fuT!#b6~!#b6K!sU$M!sU'1!sR4Q1ZQ2h!$>-$7Bg00f3S7CQ2hO1S7DO6!sF$f!sF&EQ7CQ2fO1S7FO6!$n8$Q2JO2S7Gg00fRS7HQ2IQ4B!%C_&7!${O,!s9%!#8T$Q2FfK!$\d,KQ2A!sB-Q2A!${A%7JQ2YQ!#4wY!$<k&6BO1S7!t^$L!#4f+!#Aa2xQ5IO3S7MO3!#Ah,!#5r97LO3S7N!#BE,!sb$OO3S7P!sa9!t\'7KO1S7QO2S7RQ7P!t8:!tx0!t&$S!#6e5!$>:~!$>:AdQ4g!#bN+!$d`C5T!sS,!#78<!#5{C!$j<,!tAH!sS'O7O7S7T!#7Kf!$K#'7U!#E4C@!#9-C!$@{X4eQ4gg00gh!s4$jQ1:!%'{%4O3S7V!tq+W!#SBE!wQW!t@%EO2S7XQ4pQ5\!tA+Y!#Iv$!#HGc!tOAfQ4pQ!u_+!sr+!uCW!u8%!%$w'5_O3S7Z!y|H7ZQ4g!tU,O7!#jK$[O!$C7~!$C790!$kd$LQ1:f2f4!#6\,4!$lB,2f0!#6Y&\Q1Gf5!$C%$7]Q1Gf2!#ju$Df9Q1Gf4Q1KO2S7^!so'Q1Ef9O2S7_f;O2Q6W!$lY&!#K>$K!sN-!%$z%!$]Z$7`!s]%aO2Q1GQ7a!%`}%!#>`-S7b!#?%s!$=[$!u;%c!tf'}O2S7dQ35fPfQf3Q1}Q2yf4f5f9f=fLfNf@!#Xc&i2P!%%U$!$Sh$Pi2Q!s6%2!s6$Qi2R2z!#<]$R!s+$KO2!#;^+GO2S7eQ7HQ2FQ7IQ!#:i9Q!#:fD!$P\37QO1S7fO2S7gO3S7hQ7SO3S7i!#uz%j!#9D3g!s/'R!#9V,y!#;0,S7k!s[&!s/+!#:Y5fO1O2S7l!sk'h!#<43GQ7MO3S7m!#<4=7lQ7i!tF+n!t{@!#Wd+S7o!tp'!s/+n!#;S2!#;[~!#;[Ee!#;[M4d!#;[1S7p!#;^^e!tDO!$S|'7q!#LoF!#;^F!$}w$e!#6>%r!t/+s!t'ae!#O91t!#:nv!#8Q%!v4,uQ5SO7S7v!t<Z7Y!#@,A\!#9//S7wO7S7x!t<DQ!v`Vb!t?'kO3!%$H/!ymG!#=o'O7S7y!#=l~1:Q7r!#=lsd!{|K!#=^0S7zO8S7{!#`g-!$sG}!$Yk'!#=Z,0!#=Z$S7|!#=]'1!sC-1O3S7}!$%G$Gf5!$YU$!#=p%~Q1Gf3f5O2S80!#=R+4O2S81f9O2S82Q1DQ7_Q1Gf9!#;i$83O2S84!%ap%1?f!%Dv$f8O2Q1<f9f:O2S8!sz$6Q85!$tb&f9!#>:2!sX%Gf8!#=}5!#V'p!#=z$2y!u7&7!#=l%!#=j%3!#=l%>fLfM!#=n-!#=d$!#=Z$!#=T:DO2S88Q7HQ2CQ4GQ2@Q2BO2S89!#R0,!s:%!#Qm&CQ2@!%NN,2BQ2@!sD0!%~I%S8:Q2_Q1!#R3F!#;`1>!#<U+5I!#<N273!#`+5!$h#;!sr,EQ5KO3!#PlB!$5m$6gf1Q5|O4S8;!#<G~!#<G15_!$h8,UQ4eO3S8<!#;7M!%7c'O7S8=!tR<!#lO87O6S8>!t5G!tb+S8?!#<FF!#;cD!#;6[!$jNC_!#9x08@!#NsO7zO8S8A!#5pe!#LO@!#5p&2Q1vf3f1O2S8B!#5],2O3O2S8CQ1Df5!s<'Q8BO3S8DO2O2Q7~Q80!#LC'!#J-%8E!#cG$!#4b'5O2Q8E!#4[E!#4IB!#KE+7d!$go%QQ2yO2Q1}O2!#4M5=fN!$0H/!#4G;!$GE&!%s^%NQ1bQ2OQ!%t5$8!&1J$!%tv%8FQ!%uN'7e!%sN+!sT$7eQ7G!sT0GO2Q2PO3e!t3,!%}X&2!vL$H!sG'i2S2Er!wx$Sf!$E<$Q2QfJO2S8I!%{n82X!t4$!%vU47E!sH$L!&-U$!%tj+S8J!sH&2fQ8JQ1>Q2iQ!%te'2`!%t]&2k!$FV8!sN&|Q33O3S8K!$Fd=!sQ%3CQ3MO3S8L!#~5$2l!%mD'8!sS$1<!s7'Q1GQ3JQ3HO2Q3LO3S8!%xh&3U!%d['2MQ3!z;$S8O!t=&1<!sJ$X!$__$8P!sM$S!%w8$8QO2S8RQ1GQ8QQ8PO2S8S!ti'!$k[$S8T!%dL'3g!sk&U!sk$m!$I[$8VO2S8W!%+k+!%e3$3eS8X!vv$!$Kt$8Y!t5$VQ8!si$Z!#sF&!%wh$vfZ!%j^$8[O2S8\!#;2,mQ8[!#:l'1t!s7'S8]Q2m!#;=,8[!%xb%!sO$8]Q8[!#;=&^!s^$qQ1vf[Q2s!s;%!#;O8!#;R>7m!#e78!%QL'x!$|B$8`!#PH&8a!#:u+S8b!$h#9!$gz%f2Q!%Pj23!$h>+O4S8c!#;@p8>Q6IO7S8d!#;bW6G!#Oe05S!#O8G!%>#e!%<9,5bO8S8e!#8[kB!$%+@>!#8=-!&GP$2S8f!zA&6Of1!%;N$!}f%4{Q61O2Q!%Jz$5if5O2!$AO&S8g!#85^!s+$!$64&!$$n%1vf_!%oe$8hO3Q1GQ39Q8hO2S8if3Q44f_Q39Q3<!#8O%A!#8M&i2T!#\N$3!s6$Ti2U!s6%!%^m$Ui2V2z!#\j$V!s+$F!|v&M!%]L%3S8je!~K,!#u:L!$$3'8MQ8NQ!#4d'8RQ!#48'!%:9$3S8kf1Q8W!$@V%8\Q8^Q!}|V!}b&!#]r'GO3S8lQ5J!#F-98lQ!~/+!$#P7!}M\8dQ6LO!#~Ce!%'~,!{q~!{q4!{^$!$ro'4Q6O!#6o$!{q$1Q4{!{l%5gQ5fO2Q!{Wn<Q8hQ39O2S8mQ!{CB!{9%!{/%!{%8!%@Y$3S8n!{%-Q8Z!$`i+!%?3$3eS8o!sH,S8p!{NR!$={j!tc&oQ6^O3!#>w$!|M?!$s#$S8q!|M%!uL,!$s&%S8r!un;!$s,%S8s!~;|!$p'$S8t!tl3!$p-%S8u!tl;!$p1%S8v!tl\!wYRS8w!$%4QQ!$d2:!#DL?!#D>&!vW88Tf1Q8YQ!#Az'!#5a9Q7:Q!$SB&8m!|2%^!|4-9fAf\!|4F!#8%w!#7sJ!#3}28b!#6v+!#U_C!$O2bf!%d^08x!#bed!$Bt,8>!#Q{g!#7A5!#6}$x!#70$!%wW$!$Z4%9!#Po^!ya%!y\05fC!y\$:!y\E!#6\0!#6:~!t/$w!$3mh7EQ!$3:$ZQ7E!#P^$7CQ7EO1O6Q!#`6'89Q!#_BM!#_E4!#us,7OO3S8y!#^{:NQ!$0^,!sB4!#@j%B!$10$8z!sP48y!$1Ay!#]r=!|q?8<!|q$!#^c&Q!#]TI!#qB}!tZ-!#]/F!#q^Z5bQ7w!t--!#]h+!$'A~!$'A+8C!#S=&Bf2O2Q!#]J%1Gf2!#ly$DQ81Q7^O2S8{Q82Q1Df;Q83!$&]%!#]T&!%aJ+!#k8N!$&-S<Q1EQ35O2Q!#k269f=f>fLfN!$B9/!#]eC8F!#[f%!#\o81QO2S8|!sG'!vq$Sf!$@NJi2W2E!&sy$Wf!#]F$fGQ22O2Q28Q29Q!&^?'2>Q!&]n-8|Q2L!tC&f1Q!&Zc+!&WP,2b!&V?@2d!#^342h!#]i6g!#]i-lQ1yQ1lfMO2S8}!&Gv$8~!#\3%!s7&!#Z1&!&f,%!s<&O3S90!&JD&pfNO2!#Zl$91Q!#\t+yQ1}fOO2S92!&Ew$93!st$sQ92O2S94!u{'af1Q31O!&^O'x!&Q~$32!t7%5!&H|+yfPO2S96!&Du$97!&Q;%30O2S9!&b~$<!s7'Q1GQ30!&Q;$31O3S99Q1bQ!&P~$1yQ27fRO2S9:!&Es&7Q2xO2S9;Q9:!#c<$S9<!uF,!&Pw%yQ3>fSO2S9=!&HN&>Q27O2S9>Q9=!s]%?O2S9@Q1GQ9!&P{%9!#a9,!u]%3D!&NN$9B!%HY$9CO3S9D!uc%!&O;$1yQ3IfTO2S9!&PY'IQ3>O2S9FQ9E!t;%GO2S9HQ2l!sy,I!u&'D!&OI/DO2Q9BO3S9J!w/$MQ3UO2S9K!u\,2SQ3XO2S9L!s[$X!#a&$9!&Za&!&Nn&3cO2S9NO3S9O!&Uz%m!&DF$9P!&MO&_O2S9QQ!&MO+_!tX&_!&MO%cO3S9R!v&$kQ3mO2S9S!w6-oQ3!yj$T!s[$q!&L6$9UQ!#c$&3|Q3~O2S9VQ!#bX%!$Lp$1GQ3~!&6C$9W!#bU&BQ39f]O2S9X!#bJ+!s9%!uQ$!&GQ$!sI&Yf]!$:4,]Q39!sL+9YQ39!#bF%9Z!s[$<f^O2S9[Q1!%glP!#aH74X!#aH-Wf4!%J`,9\O4S9]!%vYd!#G+@!&/,,5\!$?U,\O3O3S9^!$%k2!%h7^Q4}!%rE&!&=v$eO2S9_Q3UQ3Xf5f=O7S9`!#84,Ui2X!#]B$!&=I$Xi2Y2z!#]^$Y!s+$4O2S9a!#L4'F!#L4P!#UA$9b!y5$g!#5j$9cQ9QQ9RQ!z]+9TQ9U!{y,5oO3S9df1Q9V!z/&9XQ9ZQ!y'7!#]BD8l!%#]$9e!#hN8EQ9e!#]7>!%Q;/Wf5!#h5&6gO!$jbq7@!$3DC5T!#Mh,9fO7S9g!#ho=!suF!$\l+9hO7S9i!$8ea5\!%3X09j!sua_!$2-/S9k!#DaC!#iU,S!#{/~!#{//!&KB$1!#iP%!&5q&!#ic,0!#`l'f5f!|d$l!%Tc$2O2Q5jf:!#Pj^!#Cr'!$xT$b!#9l%mf3Q9_fbfcQ3Xf4fAfKfEO;!~_/!~U%!~O1!}A-qO3S9n!~Z-Q9WQ9a!sH-!%BS'!%Ff$9o!~|R!$jqR1GQ9G!%}`$9pQ9IQ9JQ!#<a'9LQ!#<K'53Q9NO3f1Q9P!#3x88k!#3j'69!#3j=Q!#9o>!#98D!#Y>a9^!%z0tQ6;Q!#8W0!xv7S9q!#Vw'!xk+!#fC%!#8WVQ!#8I@!%x%$!ww$V!#gd0q!yz0Q9W!sE1!zA1!z>~!{G$r!#YCR!$QF$96O2S9sQ98Q99Q!#G1'9@Q9!#hb,!#F5$tf1Q9H!{C@q!{C$S9u!{F>!sQ+3!s|$v!{TT!#;p'!#XF2S9w!%Gj2!#BR%!#BK,!%f,-9x!#;sE!%utC!#8KO!$7|95!$}M&!|HR=S9y!v<1<!#8C&=Q1<Q61f3!&'L5!#7g<=S9z!#7X$9_!#7G$9fKfEO7!}MC!xF-[O3S9{!|&<q!%q[,!#7E%|!}jk8q!ye%!#oe%!~~,s!}A\S9}!#8\R!#8QAt!#8QB!sN+!%uY%9VQ9q!s<-[!#4$=t!v|3!vylt!vy&u!vy2v!t:\!#5<S~!#5<Q!#r7U8~Q90Q!#X3'93Q94Q95f1Q97!#5}89D!#5o=9Of1Q9b!vt<!#Jp[!$%1:xO3!&Hw$:0!$4H::0!#JxKVf4!#Qe&9\O4S:1!#J{Y!#J/<4uQ9h!#gHGA!#70C!#IL+!#q?&!#?pX!s+$!#H'7!#H$+!$R^+3f1O3S:2!#H'$4!s<+0O3S:!#H-%G!$D^$Q9lf8!#GtQ!#Gn/!#Gd'!#Gb$9fAO9!uH$!#7A>!#GR1!#G3~!t/$!#?sS!#?h:!#?Z?!#?L?!#?>J!|i<8a!|H-K!|==!{x\!{u>fO7Q!#RQF!&Qfa!$dZ$!$_;'!}6D5!#Qyj!$3TF>!|Z%!|d'5Q!|X'<f1!'bf$G!&6_$!$\|$5O2S:4!#QfY!$3U59m!#dJ$fbO2!}$3!#QdG!#A71!#@pT!#?\T!#;d~!#|<=BQ7DO6Q7GQ!%0@$!$se^7RQ!#{$5!#;&17RO3!#|B$:5!#{|8gQ:5!#|@:!$s{-I!$\YD!#|+D!%'PD!%&{D5X!sHD!#`+9uQ7WO7S:6!sg[YQ5S!~[-!$~nq!xc87\Q7]!#\b$2O2Q8{!$f~$f:O2Q!$|ilf0Q7c!$|J@!#yRF!${}g7g!{>,S:7!sE&!${b5h!z\-!s/$5EQ!%7l6!sj,!$yv-!s/1!tL/7m!{O:O!$+]k!$y$<5SQ!$x%H!$wFa!%s>%e!#:oI!|BE!$u[D!$t5,!$qW0!$qU}7|!$H2$!$q$%7~!|Y%3!|Y%84Q86Q1<Q7`!$oq17!#;|$7!$oqV!}&M1<fP!$bB$!$og=@!$']M8G!$'U28|Q!$a<+!vK$!$a6$8I!$%C3W!$`-IW!$`-$:8!$B`$!'Qo%~O2S:9Q!$#Z'2~!va$Q2~!$#Z%2O3S::!$#Z%9;O2S:!'QC,3=Q9>O2S:<Q1GQ9>!#~e$:=!tC-CO3S:>!#~O'9FO2S:?!%k^&!$C?,9yQ!#Z8&3gfYQ2mf7fAf;!#Z8/!vg&O2!t0-[O3S:@!vE%!#h{+F!#h{$:A!#V9+2W!#V9,!#Sw$:B!#@EL!$Kf':9Q::Q!u~+:<Q!uh/!#d{%:?!tG1q!tG0Q!tf3t!sE0!tcRS:C!$Hpj!y6'!uZ8!x6$!x'7!~$3!#c-39x!$`p-!#~N,!#b~D!#l6D!$EyPu!#IN_!#4a2<Q4z!$EL-3O2Q:4f7!#HoR!{_+XQ2SQ2mf3f=f;O8!{b8!{T1!{&U!yET!%QE:!#41'!#4m4!$9:Z!sU$W!sULQ1NfFg00hKS:DQ18Q1wQ1{O3O2g00hhS:EfF!s:+!$;N'NfFQ1[f;f:fDfCO4O!$6u&1qQ2pO!'rs'p!'w;%!'bY$3ei2Z2Rs!tH$Zi2[2Ra!s2$[!s~']Q1hO3eO8!'|S&iO2O8Q1_f6f0O1O6!+&^%!'po$df7O3S:FO2S:Gg00jOfD!s<&!sP'!uJ&\Q1^O!yq$EfD!s5+!uE-DQ1OQ:F!+'[$O2Q:G!t|$\2H!$<}$\!s+$5f1f0O2!x<-12!s/$!vr&!&vy$0i2]2I!#=:$]!s+$1i2^2s!'m[$^i2_1!'P$$_!su%i2`1p!sz$12`!sz%122122i2a2a!sz%af6f!u#07Q1Of6f5!%Fy&N!&RS$!u+$b2R!'IR$!+,6$Mi2c3Hlh!s3$c!tq'd2hi!s2$di2e2l!#uu$!z'%!'0b$`o").
Qed.

Lemma page_in_ranges_subtract_in : forall (p : word) l lo hi,
  ivs_wf l -> lo <= bv_unsigned p < hi ->
  page_in_ranges p (maps_subtract l lo hi) = false.
Proof.
  intros p l lo hi Hwf Hp. pose proof (u64_range p) as Rp.
  destruct (page_in_ranges p (maps_subtract l lo hi)) eqn:E; [|reflexivity]. exfalso.
  pose proof (page_in_ranges_covers p _ (bv_unsigned p) E ltac:(unfold page_size; lia)) as C.
  rewrite in_ivs_covered in C.
  destruct (maps_subtract_sem l lo hi Hwf ltac:(lia)) as (_ & _ & Cv). rewrite Cv in C.
  apply andb_prop in C as [_ C]. apply negb_true_iff in C. unfold in_rng in C.
  apply andb_false_iff in C as [C|C]; [apply Z.leb_gt in C | apply Z.ltb_ge in C]; lia.
Qed.

Lemma page_in_ranges_cons_in : forall (p a n : word) l,
  bv_unsigned a <= bv_unsigned p -> bv_unsigned p + page_size <= bv_unsigned a + bv_unsigned n ->
  page_in_ranges p ((a, n) :: l) = true.
Proof.
  intros p a n l H1 H2. rewrite page_in_ranges_cons. cbn [fst snd]. apply orb_true_iff. left.
  apply andb_true_intro. split; apply Z.leb_le; lia.
Qed.

Lemma page_in_ranges_cons_out : forall (p a n : word) l,
  (bv_unsigned p + page_size <= bv_unsigned a \/ bv_unsigned a + bv_unsigned n <= bv_unsigned p) ->
  0 < bv_unsigned n ->
  page_in_ranges p ((a, n) :: l) = page_in_ranges p l.
Proof.
  intros p a n l H Hn. rewrite page_in_ranges_cons. cbn [fst snd]. unfold page_size in *.
  destruct (Z.leb_spec (bv_unsigned a) (bv_unsigned p)); destruct (Z.leb_spec (bv_unsigned p + 4096) (bv_unsigned a + bv_unsigned n)); cbn; try reflexivity. exfalso. lia.
Qed.

Lemma page_base_facts : forall a : word,
  bv_unsigned (page_base a) <= bv_unsigned a /\ bv_unsigned a < bv_unsigned (page_base a) + 4096
  /\ bv_unsigned (page_base a) mod 4096 = 0.
Proof.
  intros a. unfold page_base, page_base_of, page_size. pose proof (u64_range a) as Ha.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
  assert (H : 0 <= bv_unsigned a / 4096 * 4096 <= bv_unsigned a) by lia.
  rewrite u64_lit by lia. split; [lia|]. split; [lia|]. rewrite Z.mod_mul by lia. reflexivity.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma page_of_byte_in_aligned : forall (x : word) lo hi,
  lo mod 4096 = 0 -> hi mod 4096 = 0 -> lo <= bv_unsigned x < hi ->
  lo <= bv_unsigned (page_base x) /\ bv_unsigned (page_base x) + 4096 <= hi.
Proof.
  intros x lo hi Hlo Hhi Hx. pose proof (page_base_facts x) as (P1 & P2 & P3).
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma page_of_byte_out_aligned : forall (x : word) lo hi,
  lo mod 4096 = 0 -> hi mod 4096 = 0 -> (bv_unsigned x < lo \/ hi <= bv_unsigned x) ->
  bv_unsigned (page_base x) + 4096 <= lo \/ hi <= bv_unsigned (page_base x).
Proof.
  intros x lo hi Hlo Hhi Hx. pose proof (page_base_facts x) as (P1 & P2 & P3).
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma zfill_in : forall (a n : word) m (x : word),
  bv_unsigned a <= bv_unsigned x < bv_unsigned a + bv_unsigned n -> zfill a n m x = Some (Z_to_bv 8 0).
Proof.
  intros a n m x Hx. unfold zfill, zmem.
  rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
Qed.

Lemma unfill_in : forall (a n : word) m (x : word),
  bv_unsigned a <= bv_unsigned x < bv_unsigned a + bv_unsigned n -> unfill a n m x = None.
Proof.
  intros a n m x Hx. unfold unfill.
  rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
Qed.

Lemma mrestrict_at : forall (H : word -> bool) M (x : word),
  mrestrict H M x = if H x then None else M x.
Proof. reflexivity. Qed.

Lemma v_addi_pc : forall p, 0 <= p -> p + 4 < 2 ^ 64 -> v_addi (Z_to_bv 64 p) 4 = Z_to_bv 64 (p + 4).
Proof. intros p H0 H4. unfold v_addi. rewrite u64_lit by lia. reflexivity. Qed.

Lemma is_ecall_at_sound : forall SEGS cs, is_ecall_at SEGS cs = true ->
  exists w, fetch_word SEGS (Z_to_bv 64 (pc cs)) = Some w /\ is_ecall w = true /\ 0 <= pc cs /\ pc cs + 4 < 2 ^ 64.
Proof.
  intros SEGS cs H. unfold is_ecall_at in H.
  apply andb_prop in H as [H Hf]. apply andb_prop in H as [H0 H4]. apply Z.leb_le in H0. apply Z.ltb_lt in H4.
  destruct (fetch_word SEGS (Z_to_bv 64 (pc cs))) as [w|] eqn:Hw; [|discriminate].
  exists w. unfold two64 in H4. auto.
Qed.

(* the checker reads the ecall's word over SEGS; the run fetches it over SEGS ++ VSEGS,
   and a non-executable tail does not change a fetch. Two shapes: this
   text's and AsanNodesLibE's (pc bounds first). *)
Lemma is_ecall_at_sound_r : forall SEGS VSEGS, Forall (fun s => seg_executable s = false) VSEGS ->
  forall cs, is_ecall_at SEGS cs = true ->
  exists w, fetch_word (SEGS ++ VSEGS) (Z_to_bv 64 (pc cs)) = Some w /\ is_ecall w = true /\ 0 <= pc cs /\ pc cs + 4 < 2 ^ 64.
Proof.
  intros SEGS VSEGS NX cs H. rewrite (ac_fetch_word_app SEGS VSEGS NX). exact (is_ecall_at_sound SEGS cs H).
Qed.

Lemma is_ecall_at_sound_rE : forall SEGS VSEGS, Forall (fun s => seg_executable s = false) VSEGS ->
  forall cs, is_ecall_at SEGS cs = true ->
  0 <= pc cs /\ pc cs + 4 < two64 /\ exists w, fetch_word (SEGS ++ VSEGS) (Z_to_bv 64 (pc cs)) = Some w /\ is_ecall w = true.
Proof.
  intros SEGS VSEGS NX cs H. destruct (is_ecall_at_sound_r SEGS VSEGS NX cs H) as (w & Hf & He & H0 & H4).
  split; [exact H0|]. split; [unfold two64; exact H4|]. exists w. split; [exact Hf | exact He].
Qed.

Lemma page_up_eq : forall len, page_up len = page_round_up_Z len.
Proof. intros. unfold page_up, page_round_up_Z, page_size. f_equal. f_equal. lia. Qed.

Lemma env_agree_le' : forall b b' E E', env_agree b' E E' -> (b <= b')%nat -> env_agree b E E'.
Proof. intros b b' E E' [H1 H2] Hle. split; [|exact H2]. intros n Hn. apply H1. lia. Qed.

Lemma env_agree_refl' : forall b E, env_agree b E E.
Proof. intros. split; [intros; reflexivity | reflexivity]. Qed.

Lemma env_agree_trans' : forall b E1 E2 E3, env_agree b E1 E2 -> env_agree b E2 E3 -> env_agree b E1 E3.
Proof. intros b E1 E2 E3 [A1 B1] [A2 B2]. split; [intros n Hn; rewrite A1 by lia; apply A2; lia | congruence]. Qed.

Lemma ext1_agree'' : forall E v a, env_agree v E (ext1 E v a).
Proof.
  intros E v a. split; [|reflexivity]. intros n Hn. cbn [ext1 ev].
  destruct (Nat.eqb_spec n v); [lia | reflexivity].
Qed.

Lemma nth_sr_vars_lt' : forall b sr r, AP.sr_vars_lt b sr = true -> (r < 32)%nat -> AP.expr_vars_lt b (nth r sr (ELit 0)) = true.
Proof.
  intros b sr. induction sr as [|x t IH]; intros r H Hr; [destruct r; reflexivity|].
  cbn [AP.sr_vars_lt] in H. apply andb_prop in H as [H1 H2]. destruct r as [|r]; [exact H1|]. cbn [nth]. apply IH; [exact H2 | lia].
Qed.

Lemma elenZ_lit'' : forall E z, 0 <= z < 2 ^ 64 -> elenZ E (ELit z) = z.
Proof. intros E z Hz. unfold elenZ. cbn [edenot]. rewrite u64_lit by lia. reflexivity. Qed.

Lemma aluop_eqb_refl : forall o, aluop_eqb o o = true.
Proof. intros []; reflexivity. Qed.
Lemma mulop_eqb_refl : forall o, mulop_eqb o o = true.
Proof. intros []; reflexivity. Qed.
Lemma expr_eqb_refl : forall e, expr_eqb e e = true.
Proof.
  induction e; cbn; rewrite ?aluop_eqb_refl, ?mulop_eqb_refl, ?IHe1, ?IHe2, ?IHe, ?Z.eqb_refl, ?Nat.eqb_refl, ?Bool.eqb_reflx; reflexivity.
Qed.
Lemma amap_eqb_refl : forall m, amap_eqb m m = true.
Proof. intros [b l k]. unfold amap_eqb. cbn. rewrite !expr_eqb_refl. destruct k; reflexivity. Qed.

Lemma seps_filter : forall f l, seps l -> seps (List.filter f l).
Proof.
  intros f l H. induction H as [|p l Hf Hl IH]; cbn; [constructor|].
  destruct (f p); [|exact IH]. constructor; [|exact IH].
  apply Forall_forall. intros q Hq. apply filter_In in Hq as [Hq _]. exact (proj1 (Forall_forall _ _) Hf q Hq).
Qed.

Lemma sum_sizes_filter_le : forall f l, sum_sizes (List.filter f l) <= sum_sizes l.
Proof.
  intros f l. induction l as [|[b s] l IH]; cbn; [lia|]. pose proof (u64_range s). destruct (f (b, s)); cbn; lia.
Qed.

Lemma A_bytes_app' : forall l1 l2, A_bytes (l1 ++ l2) = A_bytes l1 + A_bytes l2.
Proof. intros l1 l2. induction l1; cbn [A_bytes app]; [lia|]. rewrite IHl1. lia. Qed.

Lemma A_bytes_flat_map_split : forall {T} (f : T -> list (Z * Z)) (g : T -> bool) l r,
  A_bytes (flat_map f (List.filter g l ++ (List.filter (fun x => negb (g x)) l ++ r))) = A_bytes (flat_map f (l ++ r)).
Proof.
  intros T f g l r. rewrite !flat_map_app, !A_bytes_app'. induction l as [|x l IH]; cbn; [lia|].
  destruct (g x); cbn; rewrite !A_bytes_app'; lia.
Qed.

Lemma in_flat_map_split : forall {T U} (f : T -> list U) (g : T -> bool) l r y,
  In y (flat_map f (List.filter g l ++ (List.filter (fun x => negb (g x)) l ++ r))) <-> In y (flat_map f (l ++ r)).
Proof.
  intros T U f g l r y. rewrite !in_flat_map. split.
  - intros (x & Hx & Hy). exists x. split; [|exact Hy]. apply in_app_iff in Hx as [Hx|Hx]; [apply filter_In in Hx as [Hx _]; apply in_app_iff; left; exact Hx|].
    apply in_app_iff in Hx as [Hx|Hx]; [apply filter_In in Hx as [Hx _]; apply in_app_iff; left; exact Hx|]. apply in_app_iff; right; exact Hx.
  - intros (x & Hx & Hy). exists x. split; [|exact Hy]. apply in_app_iff in Hx as [Hx|Hx].
    + destruct (g x) eqn:E; [apply in_app_iff; left; apply filter_In; auto|].
      apply in_app_iff; right. apply in_app_iff; left. apply filter_In. rewrite E. auto.
    + apply in_app_iff; right. apply in_app_iff; right. exact Hx.
Qed.

Lemma sum_count_filter_le : forall (P P' : Z -> bool) (f : word * word -> bool) l,
  (forall q, In q l -> f q = true -> forall x, B q <= x < B q + S q -> P' x = P x) ->
  sum_count P' (List.filter f l) <= sum_count P l.
Proof.
  intros P P' f l H. induction l as [|q l IH]; cbn; [lia|].
  assert (IH' := IH ltac:(intros q' Hq'; apply H; right; exact Hq')).
  destruct (f q) eqn:E; cbn; [|unfold iv_count in *; pose proof (zcount_nonneg P (B q) (Z.to_nat (S q))); lia].
  unfold iv_count in *. rewrite (zcount_ext P' P); [lia|].
  intros x Hx. apply (H q (or_introl eq_refl) E). pose proof (S_range q). rewrite Z2Nat.id in Hx by lia. lia.
Qed.

Lemma filter_map_ext : forall {T U} (h : T -> U) (f : U -> bool) (f' : T -> bool) l,
  (forall x, In x l -> f (h x) = f' x) -> List.filter f (map h l) = map h (List.filter f' l).
Proof.
  intros T U h f f' l H. induction l as [|x l IH]; cbn; [reflexivity|].
  rewrite (H x (or_introl eq_refl)). rewrite (IH ltac:(intros y Hy; apply H; right; exact Hy)).
  destruct (f' x); reflexivity.
Qed.

Lemma alloc_top_isp : forall h h', vm_init_sp h' = vm_init_sp h -> alloc_top h' = alloc_top h.
Proof. intros h h' E. unfold alloc_top. rewrite E. reflexivity. Qed.

Lemma mmap_flags_core_22 : mmap_flags_core (Z_to_bv 64 34) = 34%Z.
Proof. vm_compute. reflexivity. Qed.
Lemma mmap_flags_core_32 : mmap_flags_core (Z_to_bv 64 50) = 50%Z.
Proof. vm_compute. reflexivity. Qed.
Lemma mmap_flags_core_4022 : mmap_flags_core (Z_to_bv 64 16418) = 34%Z.
Proof. vm_compute. reflexivity. Qed.
Lemma mmap_flags_core_4032 : mmap_flags_core (Z_to_bv 64 16434) = 50%Z.
Proof. vm_compute. reflexivity. Qed.
Lemma mmap_noreserve_b_22 : mmap_noreserve_b (Z_to_bv 64 34) = false.
Proof. reflexivity. Qed.
Lemma mmap_noreserve_b_32 : mmap_noreserve_b (Z_to_bv 64 50) = false.
Proof. reflexivity. Qed.
Lemma mmap_noreserve_b_4022 : mmap_noreserve_b (Z_to_bv 64 16418) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mmap_noreserve_b_4032 : mmap_noreserve_b (Z_to_bv 64 16434) = true.
Proof. reflexivity. Qed.

Lemma with_mmap_backing_plain : forall flags a n m,
  mmap_noreserve_b flags = false -> with_mmap_backing flags a n m = m.
Proof. intros flags a n m H. unfold with_mmap_backing. now rewrite H. Qed.

Lemma with_mmap_backing_lazy : forall flags a n m,
  mmap_noreserve_b flags = true -> with_mmap_backing flags a n m = vm_add_lazy a n m.
Proof. intros flags a n m H. unfold with_mmap_backing. now rewrite H. Qed.

Lemma with_mmap_backing_halted : forall flags a n m,
  m_halted (with_mmap_backing flags a n m) = m_halted m.
Proof. intros. unfold with_mmap_backing. destruct (mmap_noreserve_b flags); reflexivity. Qed.

Lemma with_mmap_backing_fs : forall flags a n m,
  m_fs (with_mmap_backing flags a n m) = m_fs m.
Proof. intros. unfold with_mmap_backing. destruct (mmap_noreserve_b flags); reflexivity. Qed.

Lemma with_mmap_backing_vmmaps : forall flags a n m,
  m_vmmaps (with_mmap_backing flags a n m) = m_vmmaps m.
Proof. intros. unfold with_mmap_backing. destruct (mmap_noreserve_b flags); reflexivity. Qed.

Lemma mmap_gates_core34 : forall flags,
  mmap_flags_core flags = 34%Z ->
  mmap_modeled_b (Z_to_bv 64 3) flags (Z_to_bv 64 0) = true
  /\ mmap_modeled_b (Z_to_bv 64 0) flags (Z_to_bv 64 0) = false
  /\ mmap_noaccess_b (Z_to_bv 64 0) flags (Z_to_bv 64 0) = true.
Proof.
  intros flags Hc. unfold mmap_modeled_b, mmap_noaccess_b. rewrite Hc.
  repeat split; vm_compute; reflexivity.
Qed.

Lemma mmap_flags_core_104022 : mmap_flags_core (Z_to_bv 64 0x104022) = 1048610%Z.
Proof. vm_compute. reflexivity. Qed.
Lemma mmap_noreserve_b_104022 : mmap_noreserve_b (Z_to_bv 64 0x104022) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mmap_gates_core_nr : forall flags prot,
  mmap_flags_core flags = 1048610%Z ->
  mmap_modeled_b prot flags (Z_to_bv 64 0) = false
  /\ mmap_noaccess_b prot flags (Z_to_bv 64 0) = false
  /\ mmap_fixed_noaccess_b prot flags (Z_to_bv 64 0) = false
  /\ mmap_fixed_rw_b prot flags (Z_to_bv 64 0) = false
  /\ mmap_noreplace_noaccess_b (Z_to_bv 64 0) flags (Z_to_bv 64 0) = true
  /\ mmap_noreplace_noaccess_b (Z_to_bv 64 3) flags (Z_to_bv 64 0) = false
  /\ mmap_noreplace_rw_b (Z_to_bv 64 3) flags (Z_to_bv 64 0) = true.
Proof.
  intros flags prot Hc.
  unfold mmap_modeled_b, mmap_noaccess_b, mmap_fixed_noaccess_b, mmap_fixed_rw_b,
    mmap_noreplace_noaccess_b, mmap_noreplace_rw_b, mmap_noreplace_flags_b.
  rewrite Hc. repeat split; try (vm_compute; reflexivity).
  all: destruct (bv_unsigned prot =? _)%Z; vm_compute; reflexivity.
Qed.

Lemma mmap_gates_core50 : forall flags prot,
  mmap_flags_core flags = 50%Z ->
  mmap_modeled_b prot flags (Z_to_bv 64 0) = false
  /\ mmap_noaccess_b prot flags (Z_to_bv 64 0) = false
  /\ mmap_fixed_noaccess_b (Z_to_bv 64 0) flags (Z_to_bv 64 0) = true
  /\ mmap_fixed_noaccess_b (Z_to_bv 64 3) flags (Z_to_bv 64 0) = false
  /\ mmap_fixed_rw_b (Z_to_bv 64 3) flags (Z_to_bv 64 0) = true.
Proof.
  intros flags prot Hc. unfold mmap_modeled_b, mmap_noaccess_b, mmap_fixed_noaccess_b, mmap_fixed_rw_b.
  rewrite Hc. repeat split; try (vm_compute; reflexivity).
  all: destruct (bv_unsigned prot =? _)%Z; vm_compute; reflexivity.
Qed.

Lemma region_free_not_contains : forall l (lo n : word),
  (0 < bv_unsigned n)%Z ->
  region_free l lo n = true -> map_contains l lo n = false.
Proof.
  intros l lo n Hn Hfree. unfold map_contains.
  apply Bool.not_true_iff_false. intros H. apply existsb_exists in H as ([b s] & Hin & H).
  cbn [fst snd] in H. apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  pose proof (State.region_free_In _ _ _ _ _ Hfree Hin) as Hov.
  unfold iv_overlap in Hov. apply andb_false_iff in Hov as [Hov|Hov]; apply Z.ltb_ge in Hov; lia.
Qed.

Lemma mmap_errnos_ENOMEM : forall e, In e mmap_errnos -> e = ENOMEM.
Proof. intros e [<-|[]]. reflexivity. Qed.
Lemma mprotect_errnos_ENOMEM : forall e, In e mprotect_errnos -> e = ENOMEM.
Proof. intros e [<-|[]]. reflexivity. Qed.

Lemma errno_ret_ENOMEM : errno_ret ENOMEM = Z_to_bv 64 (two64 - 12).
Proof. apply bv_eq. reflexivity. Qed.

Lemma srz_cases_m : forall segs c (I : Type) (nx : I -> config) (T : I -> TSet) (i0 : I),
  node_ok segs c I (fun _ => []) nx ->
  (forall i, srealizes segs (nx i) (T i)) ->
  srealizes segs c (t_alt T).
Proof.
  intros segs c I nx T i0 Hnode Hc.
  apply (srz_conseq segs c (t_alt (fun i => t_emit [] (T i)))).
  - apply (srz_node segs c I (fun _ => []) nx T i0 Hnode Hc).
  - intros tr. split.
    + intros [i Hi]. exists i.
      exact (proj1 (t_emit_nil_eq (T i) (srealizes_nonempty segs _ _ (Hc i)) tr) Hi).
    + intros [i Hi]. exists i.
      exact (proj2 (t_emit_nil_eq (T i) (srealizes_nonempty segs _ _ (Hc i)) tr) Hi).
Qed.

(* The tactics the filtered converse needs: case on every boolean test left in the goal (never on a
   constructor), and close a "still running" goal through the model updates of this file. *)
Local Ltac split_ifs :=
  repeat (match goal with |- context [if ?b then _ else _] =>
            lazymatch b with true => fail | false => fail | _ => destruct b eqn:? end end; cbn [eff_ret]).
Local Ltac halted_tac :=
  first [ assumption
        | rewrite ?with_mmap_backing_halted; unfold mmap_model, noaccess_model, mprotect_model;
          rewrite ?with_vmmaps_halted; assumption ].

(* the kernel's answer is Linux's placement for the call's hint
   (RefNodes.grant_ok_na_pin hint = Placement.linux_place_is), which lies below the allocation top; the length facts
   are what Placement.linux_place_is_admissible asks for. *)
Lemma pin_not_errno : forall hint model (a : word) nZ,
  (0 < nZ)%Z -> (nZ mod page_size = 0)%Z -> grant_ok_na_pin hint model a nZ = true ->
  errno_ret_in mmap_errnos a = false.
Proof. exact grant_na_pin_not_errno. Qed.

Definition pin_guard (m : Model) (a : word) (n : Z) : bool :=
  (bv_unsigned a mod page_size =? 0)%Z && (0 <? bv_unsigned a)%Z
  && (bv_unsigned a + n <=? alloc_top (m_vmmaps m))%Z
  && region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) a (Z_to_bv 64 n).

Lemma pin_guard_of_pin : forall hint m a n,
  (0 < n)%Z -> (n mod page_size = 0)%Z -> grant_ok_na_pin hint m a n = true -> pin_guard m a n = true.
Proof.
  intros hint m a n Hn Hnal H.
  destruct (grant_ok_na_pin_unpack _ _ _ _ Hn Hnal H) as (H1 & H2 & H3 & H4).
  unfold pin_guard.
  rewrite (proj2 (Z.eqb_eq _ _) H1), (proj2 (Z.ltb_lt _ _) H2), (proj2 (Z.leb_le _ _) H3), H4.
  reflexivity.
Qed.

Lemma fixed_not_errno5 : forall model (addr : word) (len : Z),
  (0 < len)%Z -> (bv_unsigned addr + page_round_up_Z len <= alloc_top (m_vmmaps model))%Z ->
  errno_ret_in mmap_errnos addr = false.
Proof.
  intros model addr len Hlen Htop. pose proof (page_round_up_Z_bounds len ltac:(lia)).
  apply errno_ret_in_below; [reflexivity|].
  alloc_top_bounds. unfold two_pow_64 in *. lia.
Qed.

Section OurSpecNodes.
Variable segs : list Segment.

Lemma stepacc_ecall_epend : forall regs pc mem rom w,
  fetch_word segs pc = Some w -> is_ecall w = true ->
  RiscvSemantics.step_accesses segs (mkst regs pc mem rom)
  = MachineOk (@mkAccessReport machine_state (epend regs pc mem rom (getr regs 17)) []).
Proof.
  intros regs pc mem rom w Hfetch Hecall.
  unfold RiscvSemantics.step_accesses. cbn [ms_pc ms_pc_val mkst].
  rewrite Hfetch. cbv beta iota.
  unfold RiscvSemantics.decode_exec_accesses. rewrite Hecall. cbv beta iota.
  reflexivity.
Qed.

Lemma node_instr_noacc : forall ms model ms',
  m_halted model = None ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step_accesses segs ms = MachineOk (@mkAccessReport machine_state ms' []) ->
  ShapeAlg.node_ok segs (mkCfg ms model) unit (fun _ => []) (fun _ => mkCfg ms' model).
Proof.
  intros ms model ms' Hh Hsvc Hstep.
  assert (Hacc : mi_account_step segs ms model = MachineOk (ms', model)).
  { unfold mi_account_step. rewrite Hstep. cbn [accessed_ranges access_value].
    rewrite materialize_model_accesses_nil. reflexivity. }
  split.
  - intros []. apply (sstep_cfg_instr segs _ ms model ms' model Hh Hsvc Hacc).
  - intros e st Hss. exists tt.
    inversion Hss; subst;
      match goal with
      | H : mi_account_step segs ms model = _ |- _ => rewrite Hacc in H; try discriminate; injection H as <- <-; split; reflexivity
      | H : ms_svc_pending ms = Some _ |- _ => rewrite Hsvc in H; discriminate
      end.
Qed.

Lemma srz_sys_lazy : forall regs pc mem rom model w T,
  m_halted model = None ->
  fetch_word segs pc = Some w -> is_ecall w = true ->
  srealizes segs (mkCfg (epend regs pc mem rom (getr regs 17)) model) T ->
  srealizes segs (mkCfg (mkst regs pc mem rom) model) T.
Proof.
  intros regs pc mem rom model w T Hh HF HE Hc.
  eapply srz_silent1; [| exact Hc].
  apply node_instr_noacc; [exact Hh | reflexivity | eapply stepacc_ecall_epend; eassumption].
Qed.

(* An allocation node whose successors are its grants, over the filtered step (AS.NodesFO.node_chk_fo_w). *)
Lemma node_chk_ev_mat : forall ms model x8 (I : Type)
    (effs : I -> SyscallEffect) (ms' : I -> Model) (evs : I -> list event) (i0 : I),
  m_halted model = None -> ms_svc_pending ms = Some x8 ->
  injected_family_off alloc_forced_cfg (sys_input segs ms x8) = true ->
  (forall i, check_syscall (sys_input segs ms x8) (effs i) model = CheckOk (ms' i) (evs i)) ->
  (forall i, refusal_b (sys_input segs ms x8) model (eff_ret (effs i)) = false) ->
  (forall eff m' ev, check_syscall (sys_input segs ms x8) eff model = CheckOk m' ev ->
     refusal_b (sys_input segs ms x8) model (eff_ret eff) = false ->
     exists i, eff = effs i /\ m' = ms' i /\ ev = evs i) ->
  (forall eff, check_syscall (sys_input segs ms x8) eff model <> CheckUnmodeled) ->
  (forall eff m' ev, check_syscall (sys_input segs ms x8) eff model = CheckOk m' ev -> m_halted m' = None) ->
  (forall i, syscall_effect_accesses (effs i) = []) ->
  ShapeAlg.node_ok segs (mkCfg ms model) I evs
          (fun i => mkCfg (advance_past_svc (apply_effect ms (effs i))) (ms' i)).
Proof.
  intros ms model x8 I effs ms' evs i0 Hh Hsvc Hoff H1 H2 H3 H4 H5 H6.
  pose proof (alloc_forced_family_off _ Hoff) as Hin.
  first [rewrite in_sysno_sys_input_fo in Hin | rewrite in_sysno_sys_input in Hin].
  exact (node_chk_fo_w segs ms model x8 I effs ms' evs i0 Hh Hsvc (family_off_sysno segs ms x8 Hin) H1 H2 H3 H4 H5 H6).
Qed.

Lemma epend_len : forall regs pc mem rom (len : Z),
  getr regs 11 = Z_to_bv 64 len -> (0 < len < 2 ^ 64)%Z ->
  bv_unsigned (ms_gpr (epend regs pc mem rom (getr regs 17)) 1) = len
  /\ ms_gpr (epend regs pc mem rom (getr regs 17)) 1 <> Z_to_bv 64 0.
Proof.
  intros regs pc mem rom len H11 Hlen. rewrite ms_gpr_epend1, H11. split.
  - apply u64_lit. lia.
  - intro Hc. apply (f_equal bv_unsigned) in Hc. rewrite u64_lit in Hc by lia.
    change (bv_unsigned (Z_to_bv 64 0)) with 0%Z in Hc. lia.
Qed.

Lemma mmap_rw_check : forall ms x8 model eff flags,
  bv_unsigned x8 = 222%Z ->
  ms_gpr ms 1 <> Z_to_bv 64 0 -> ms_gpr ms 2 = Z_to_bv 64 3 ->
  ms_gpr ms 3 = flags -> mmap_flags_core flags = 34%Z ->
  ms_gpr ms 4 = Z_to_bv 64 (-1) -> ms_gpr ms 5 = Z_to_bv 64 0 ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  let nZ := page_round_up_Z (bv_unsigned (ms_gpr ms 1)) in
  check_syscall (sys_input segs ms x8) eff model
  = match eff with
    | mkEffectU r [] zs [] [] [] =>
        if errno_ret_in mmap_errnos r
        then match zs with [] => CheckOk model [] | _ => CheckReject end
        else if grant_ok_na_pin (ms_gpr ms 0) model r nZ && mmap_noreserve_backed_ok flags model nZ
                && listNN_eqb zs [(r, Z_to_bv 64 nZ)]
        then CheckOk (with_mmap_backing flags r (Z_to_bv 64 nZ) (mmap_model r (Z_to_bv 64 nZ) model)) []
        else CheckReject
    | _ => CheckReject
    end.
Proof.
  intros ms x8 model eff flags Hno H1 H2 H3 Hcore H4 H5 Hdecl nZ.
  destruct (mmap_gates_core34 flags Hcore) as (Gm & _ & _).
  rewrite (mmap_check segs ms x8 model eff Hno). unfold check_mmap, check_mmap_fixed_overflow.
  assert (E1 : w_is0 (ms_gpr ms 1) = false) by (unfold w_is0; apply bv_eqb_neq; exact H1).
  rewrite E1, H2, H3, H5, mmap_off_aligned_b_0, (mmap_anon_b_of_core flags _ Hcore eq_refl), Gm. cbn [negb]. cbv beta iota zeta.
  rewrite Hdecl. fold nZ.
  destruct eff as [r ws zs us cs ci]. destruct ws; [|reflexivity].
  destruct us; [|reflexivity]. destruct cs; [|reflexivity]. destruct ci; [|reflexivity].
  destruct (errno_ret_in mmap_errnos r); [reflexivity|].
  unfold grant_ok_na_pin, mmap_model.
  destruct (mmap_noreserve_backed_ok flags model nZ); rewrite ?andb_true_r, ?andb_false_r; [reflexivity|].
  cbn [andb]. reflexivity.
Qed.

Lemma srz_mmap_rw2p : forall regs (pc : word) mem rom model w (len : Z) (flags : word) KB,
  fetch_word segs pc = Some w -> is_ecall w = true ->
  m_halted model = None ->
  getr regs 17 = Z_to_bv 64 222 ->
  getr regs 11 = Z_to_bv 64 len -> (0 < len < 2 ^ 64)%Z ->
  getr regs 12 = Z_to_bv 64 3 -> getr regs 13 = flags -> mmap_flags_core flags = 34%Z ->
  getr regs 14 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 0 ->
  place_declined_b (m_kernel model) (m_vmmaps model) (getr regs 10)
    (page_round_up_Z (bv_unsigned (getr regs 11))) = false ->
  let nZ := page_round_up_Z len in
  let n := Z_to_bv 64 nZ in
  (exists a, grant_ok_na_pin (getr regs 10) model a nZ = true /\ mmap_noreserve_backed_ok flags model nZ = true) ->
  (forall a, grant_ok_na_pin (getr regs 10) model a nZ = true -> mmap_noreserve_backed_ok flags model nZ = true ->
     srealizes segs (mkCfg (mkst (regupd regs 10 a) (v_addi pc 4) (zfill a n mem) rom)
                          (with_mmap_backing flags a n (mmap_model a n model))) KB) ->
  srealizes segs (mkCfg (mkst regs pc mem rom) model) KB.
Proof.
  intros regs pc mem rom model w len flags KB HF HE Hh H17 H11 Hlen H12 H13 Hcore H14 H15 Hdecl nZ n (a0 & Ha0 & Hb0) HB.
  eapply srz_sys_lazy; [exact Hh | exact HF | exact HE |].
  set (ms := epend regs pc mem rom (getr regs 17)).
  assert (Hno : bv_unsigned (getr regs 17) = 222%Z) by (rewrite H17; apply u64_lit; lia).
  destruct (epend_len regs pc mem rom len H11 Hlen) as [Hl1 Hne1]. fold ms in Hl1, Hne1.
  pose proof (fun eff => mmap_rw_check ms (getr regs 17) model eff flags Hno Hne1
                           ltac:(unfold ms; rewrite ms_gpr_epend2; exact H12)
                           ltac:(unfold ms; rewrite ms_gpr_epend3; exact H13) Hcore
                           ltac:(unfold ms; rewrite ms_gpr_epend4; exact H14)
                           ltac:(unfold ms; rewrite ms_gpr_epend5; exact H15)
                           ltac:(unfold ms; rewrite ms_gpr_epend0, ms_gpr_epend1; exact Hdecl)) as Hchk.
  cbv zeta in Hchk. rewrite Hl1 in Hchk. fold nZ n in Hchk.
  assert (H0 : ms_gpr ms 0 = getr regs 10) by (unfold ms; rewrite ms_gpr_epend0; reflexivity).
  rewrite H0 in Hchk. rewrite Hb0 in Hchk.
  assert (Hn0 : (0 <= nZ)%Z) by (unfold nZ; apply page_round_up_Z_nonneg; lia).
  assert (HnZpos : (0 < nZ)%Z) by (unfold nZ; apply page_round_up_Z_pos'; lia).
  assert (HnZal : (nZ mod page_size = 0)%Z) by (unfold nZ; apply page_round_up_Z_aligned').
  pose (IB := {a : word | grant_ok_na_pin (getr regs 10) model a nZ = true}).
  pose (effs := fun i : IB => match i with exist _ a _ => mkEffectU a [] [(a, n)] [] [] [] end).
  pose (ms' := fun i : IB => match i with exist _ a _ => with_mmap_backing flags a n (mmap_model a n model) end).
  apply (srz_conseq segs _ (t_alt (fun i : IB => KB))).
  - apply (srz_cases_m segs (mkCfg ms model) IB (fun i => mkCfg (advance_past_svc (apply_effect ms (effs i))) (ms' i))
             (fun _ => KB) (exist _ a0 Ha0)).
    + apply (node_chk_ev_mat ms model (getr regs 17) IB effs ms' (fun _ => []) (exist _ a0 Ha0) Hh eq_refl
             (ltac:(unfold injected_family_off; first [rewrite in_sysno_sys_input_fo, Hno | rewrite in_sysno_sys_input, Hno]; reflexivity))).
      * intros [a Ha]; cbn [effs ms']; rewrite Hchk. cbn [eff_ret].
        rewrite (pin_not_errno _ _ _ _ HnZpos HnZal Ha), Ha. cbn [andb].
        rewrite (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
      * intros [a Ha]; cbn [effs eff_ret]. rewrite (refusal_b_mmap_fo segs ms model _ _ Hno).
        exact (pin_not_errno _ _ _ _ HnZpos HnZal Ha).
      * intros [r ws zs us cs ci] m' evs Hc Er. rewrite (refusal_b_mmap_fo segs ms model _ _ Hno) in Er.
        cbn [eff_ret] in Er. rewrite Hchk in Hc. cbn [eff_ret] in Hc. rewrite Er in Hc.
        destruct ws; [|discriminate]. destruct us; [|discriminate].
        destruct cs; [|discriminate]. destruct ci; [|discriminate].
        destruct (grant_ok_na_pin (getr regs 10) model r nZ) eqn:Hg; [|discriminate].
        cbn [andb] in Hc.
        destruct (listNN_eqb zs [(r, n)]) eqn:Hl; [|discriminate].
        apply listNN_eqb_eq in Hl. subst zs. injection Hc as <- <-.
        exists (exist _ r Hg). repeat split; reflexivity.
      * intros eff Hc. rewrite Hchk in Hc. revert Hc. destruct eff as [r ws zs us cs ci].
        destruct ws, zs, us, cs, ci; cbn [eff_ret]; split_ifs; intros Hc; discriminate Hc.
      * intros eff m' evs Hc. rewrite Hchk in Hc. revert Hc. destruct eff as [r ws zs us cs ci].
        destruct ws, zs, us, cs, ci; cbn [eff_ret]; split_ifs; intros Hc; try discriminate Hc;
          injection Hc as <- <-; halted_tac.
      * intros [a Ha]; reflexivity.
    + intros [a Ha]. cbn [effs ms']. unfold ms. rewrite adv_zeros1_epend. apply HB; [exact Ha | exact Hb0].
  - intros tr. unfold t_alt. split; [intros [_ H]; exact H | intros H; exists (exist _ a0 Ha0); exact H].
Qed.

Lemma mmap_none_check : forall ms x8 model eff flags,
  bv_unsigned x8 = 222%Z ->
  ms_gpr ms 1 <> Z_to_bv 64 0 -> ms_gpr ms 2 = Z_to_bv 64 0 ->
  ms_gpr ms 3 = flags -> mmap_flags_core flags = 34%Z ->
  ms_gpr ms 4 = Z_to_bv 64 (-1) -> ms_gpr ms 5 = Z_to_bv 64 0 ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  let nZ := page_round_up_Z (bv_unsigned (ms_gpr ms 1)) in
  check_syscall (sys_input segs ms x8) eff model
  = match eff with
    | mkEffectU r [] [] us [] [] =>
        if errno_ret_in mmap_errnos r
        then match us with [] => CheckOk model [] | _ => CheckReject end
        else if grant_ok_na_pin (ms_gpr ms 0) model r nZ && listNN_eqb us [(r, Z_to_bv 64 nZ)]
        then CheckOk (with_mmap_backing flags r (Z_to_bv 64 nZ) (noaccess_model r (Z_to_bv 64 nZ) model)) []
        else CheckReject
    | _ => CheckReject
    end.
Proof.
  intros ms x8 model eff flags Hno H1 H2 H3 Hcore H4 H5 Hdecl nZ.
  destruct (mmap_gates_core34 flags Hcore) as (_ & Gm & Gn).
  rewrite (mmap_check segs ms x8 model eff Hno). unfold check_mmap, check_mmap_fixed_overflow.
  assert (E1 : w_is0 (ms_gpr ms 1) = false) by (unfold w_is0; apply bv_eqb_neq; exact H1).
  rewrite E1, H2, H3, H5, mmap_off_aligned_b_0, (mmap_anon_b_of_core flags _ Hcore eq_refl), Gm, Gn. cbn [negb]. cbv beta iota zeta.
  rewrite Hdecl. fold nZ.
  destruct eff as [r ws zs us cs ci]. destruct ws; [|reflexivity]. destruct zs; [|reflexivity].
  destruct cs; [|destruct us; reflexivity]. destruct ci; [|destruct us; reflexivity].
  destruct (errno_ret_in mmap_errnos r); [reflexivity|].
  unfold grant_ok_na_pin, noaccess_model. reflexivity.
Qed.

Lemma srz_mmap_none2p : forall regs (pc : word) mem rom model w (len : Z) (flags : word) KB,
  fetch_word segs pc = Some w -> is_ecall w = true ->
  m_halted model = None ->
  getr regs 17 = Z_to_bv 64 222 ->
  getr regs 11 = Z_to_bv 64 len -> (0 < len < 2 ^ 64)%Z ->
  getr regs 12 = Z_to_bv 64 0 -> getr regs 13 = flags -> mmap_flags_core flags = 34%Z ->
  getr regs 14 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 0 ->
  place_declined_b (m_kernel model) (m_vmmaps model) (getr regs 10)
    (page_round_up_Z (bv_unsigned (getr regs 11))) = false ->
  let nZ := page_round_up_Z len in
  let n := Z_to_bv 64 nZ in
  (exists a, grant_ok_na_pin (getr regs 10) model a nZ = true) ->
  (forall a, grant_ok_na_pin (getr regs 10) model a nZ = true ->
     srealizes segs (mkCfg (mkst (regupd regs 10 a) (v_addi pc 4) (unfill a n mem) rom)
                          (with_mmap_backing flags a n (noaccess_model a n model))) KB) ->
  srealizes segs (mkCfg (mkst regs pc mem rom) model) KB.
Proof.
  intros regs pc mem rom model w len flags KB HF HE Hh H17 H11 Hlen H12 H13 Hcore H14 H15 Hdecl nZ n (a0 & Ha0) HB.
  eapply srz_sys_lazy; [exact Hh | exact HF | exact HE |].
  set (ms := epend regs pc mem rom (getr regs 17)).
  assert (Hno : bv_unsigned (getr regs 17) = 222%Z) by (rewrite H17; apply u64_lit; lia).
  destruct (epend_len regs pc mem rom len H11 Hlen) as [Hl1 Hne1]. fold ms in Hl1, Hne1.
  pose proof (fun eff => mmap_none_check ms (getr regs 17) model eff flags Hno Hne1
                           ltac:(unfold ms; rewrite ms_gpr_epend2; exact H12)
                           ltac:(unfold ms; rewrite ms_gpr_epend3; exact H13) Hcore
                           ltac:(unfold ms; rewrite ms_gpr_epend4; exact H14)
                           ltac:(unfold ms; rewrite ms_gpr_epend5; exact H15)
                           ltac:(unfold ms; rewrite ms_gpr_epend0, ms_gpr_epend1; exact Hdecl)) as Hchk.
  cbv zeta in Hchk. rewrite Hl1 in Hchk. fold nZ n in Hchk.
  assert (H0 : ms_gpr ms 0 = getr regs 10) by (unfold ms; rewrite ms_gpr_epend0; reflexivity).
  rewrite H0 in Hchk.
  assert (Hn0 : (0 <= nZ)%Z) by (unfold nZ; apply page_round_up_Z_nonneg; lia).
  assert (HnZpos : (0 < nZ)%Z) by (unfold nZ; apply page_round_up_Z_pos'; lia).
  assert (HnZal : (nZ mod page_size = 0)%Z) by (unfold nZ; apply page_round_up_Z_aligned').
  pose (IB := {a : word | grant_ok_na_pin (getr regs 10) model a nZ = true}).
  pose (effs := fun i : IB => match i with exist _ a _ => mkEffectU a [] [] [(a, n)] [] [] end).
  pose (ms' := fun i : IB => match i with exist _ a _ => with_mmap_backing flags a n (noaccess_model a n model) end).
  apply (srz_conseq segs _ (t_alt (fun i : IB => KB))).
  - apply (srz_cases_m segs (mkCfg ms model) IB (fun i => mkCfg (advance_past_svc (apply_effect ms (effs i))) (ms' i))
             (fun _ => KB) (exist _ a0 Ha0)).
    + apply (node_chk_ev_mat ms model (getr regs 17) IB effs ms' (fun _ => []) (exist _ a0 Ha0) Hh eq_refl
             (ltac:(unfold injected_family_off; first [rewrite in_sysno_sys_input_fo, Hno | rewrite in_sysno_sys_input, Hno]; reflexivity))).
      * intros [a Ha]; cbn [effs ms']; rewrite Hchk. cbn [eff_ret].
        rewrite (pin_not_errno _ _ _ _ HnZpos HnZal Ha), Ha. cbn [andb].
        rewrite (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
      * intros [a Ha]; cbn [effs eff_ret]. rewrite (refusal_b_mmap_fo segs ms model _ _ Hno).
        exact (pin_not_errno _ _ _ _ HnZpos HnZal Ha).
      * intros [r ws zs us cs ci] m' evs Hc Er. rewrite (refusal_b_mmap_fo segs ms model _ _ Hno) in Er.
        cbn [eff_ret] in Er. rewrite Hchk in Hc. cbn [eff_ret] in Hc. rewrite Er in Hc.
        destruct ws; [|discriminate]. destruct zs; [|discriminate].
        destruct cs; [|destruct us; discriminate]. destruct ci; [|destruct us; discriminate].
        destruct (grant_ok_na_pin (getr regs 10) model r nZ) eqn:Hg; [|discriminate].
        destruct (listNN_eqb us [(r, n)]) eqn:Hl; [|discriminate].
        apply listNN_eqb_eq in Hl. subst us. injection Hc as <- <-.
        exists (exist _ r Hg). repeat split; reflexivity.
      * intros eff Hc. rewrite Hchk in Hc. revert Hc. destruct eff as [r ws zs us cs ci].
        destruct ws, zs, us, cs, ci; cbn [eff_ret]; split_ifs; intros Hc; discriminate Hc.
      * intros eff m' evs Hc. rewrite Hchk in Hc. revert Hc. destruct eff as [r ws zs us cs ci].
        destruct ws, zs, us, cs, ci; cbn [eff_ret]; split_ifs; intros Hc; try discriminate Hc;
          injection Hc as <- <-; halted_tac.
      * intros [a Ha]; reflexivity.
    + intros [a Ha]. cbn [effs ms']. unfold ms. rewrite adv_unmaps1_epend. apply HB. exact Ha.
  - intros tr. unfold t_alt. split; [intros [_ H]; exact H | intros H; exists (exist _ a0 Ha0); exact H].
Qed.

End OurSpecNodes.

Section OurSpecNodes2.
Variable segs : list Segment.

Lemma atop_room2 : forall h, alloc_top h + 8388608 < 2 ^ 64.
Proof. intros h. pose proof (alloc_top_room h) as R. unfold stack_max_size, two_pow_64 in R. lia. Qed.

Lemma mmap_fixed_gate_open : forall (h : VmMaps) (addr : word) (len : Z),
  (bv_unsigned addr mod page_size = 0)%Z -> (0 < bv_unsigned addr)%Z -> (0 < len)%Z ->
  (bv_unsigned addr + page_round_up_Z len <= alloc_top h)%Z ->
  (two_pow_64 <=? bv_unsigned addr + page_round_up_Z len)%Z = false
  /\ negb (bv_unsigned addr + page_round_up_Z len <=? alloc_top h)%Z = false
  /\ negb (bv_unsigned addr mod page_size =? 0)%Z = false
  /\ negb (0 <? bv_unsigned addr)%Z = false
  /\ (len < 2 ^ 64)%Z /\ (0 < page_round_up_Z len < 2 ^ 64)%Z.
Proof.
  intros h addr len Hal Hpos Hlen Hce. pose proof (atop_room2 h).
  pose proof (page_round_up_Z_bounds len ltac:(lia)). pose proof (u64_range addr).
  repeat split.
  - apply Z.leb_gt. unfold two_pow_64. lia.
  - rewrite (proj2 (Z.leb_le _ _) Hce). reflexivity.
  - rewrite (proj2 (Z.eqb_eq _ _) Hal). reflexivity.
  - rewrite (proj2 (Z.ltb_lt _ _) Hpos). reflexivity.
  - lia. - lia. - lia.
Qed.

Lemma mmap_fixed_rw_free_check : forall ms x8 model eff flags (addr : word) (len : Z),
  bv_unsigned x8 = 222%Z ->
  ms_gpr ms 0 = addr -> (bv_unsigned addr mod page_size = 0)%Z -> (0 < bv_unsigned addr)%Z ->
  ms_gpr ms 1 = Z_to_bv 64 len -> (0 < len)%Z ->
  (bv_unsigned addr + page_round_up_Z len <= alloc_top (m_vmmaps model))%Z ->
  ms_gpr ms 2 = Z_to_bv 64 3 -> ms_gpr ms 3 = flags -> mmap_flags_core flags = 50%Z ->
  ms_gpr ms 4 = Z_to_bv 64 (-1) -> ms_gpr ms 5 = Z_to_bv 64 0 ->
  let nZ := page_round_up_Z len in let n := Z_to_bv 64 nZ in
  region_free (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) addr n = true ->
  check_syscall (sys_input segs ms x8) eff model
  = match eff with
    | mkEffectU r [] zs [] [] [] =>
        if errno_ret_in mmap_errnos r
        then match zs with [] => CheckOk model [] | _ => CheckReject end
        else if bv_eqb r addr && listNN_eqb zs [(addr, n)] && mmap_noreserve_backed_ok flags model nZ
        then CheckOk (with_mmap_backing flags addr n (mmap_model addr n model)) []
        else CheckReject
    | _ => CheckReject
    end.
Proof.
  intros ms x8 model eff flags addr len Hno H0 Hal Hpos H1 Hlen Hce H2 H3 Hcore H4 H5 nZ n Hrf.
  destruct (mmap_fixed_gate_open (m_vmmaps model) addr len Hal Hpos Hlen Hce) as (G1 & G2 & G3 & G4 & Hlen' & HnZ).
  destruct (mmap_gates_core50 flags (Z_to_bv 64 3) Hcore) as (Gm & Gn & _ & Gfn & Gfr).
  assert (Hu1 : bv_unsigned (ms_gpr ms 1) = len) by (rewrite H1; apply u64_lit; lia).
  assert (E1 : w_is0 (ms_gpr ms 1) = false).
  { unfold w_is0. apply bv_eqb_neq. intros E. apply (f_equal bv_unsigned) in E.
    rewrite Hu1 in E. change (bv_unsigned (Z_to_bv 64 0)) with 0%Z in E. lia. }
  rewrite (mmap_check segs ms x8 model eff Hno). unfold check_mmap.
  rewrite E1, H2, H3, H5, H0, Hu1, mmap_off_aligned_b_0, (mmap_anon_b_of_core flags _ Hcore eq_refl), Gm, Gn, Gfn, Gfr. cbn [negb]. cbv beta iota zeta.
  rewrite G1, G2, G3, G4. fold nZ. fold n.
  assert (Hmc : map_contains (vm_maps (m_vmmaps model)) addr n = false).
  { apply region_free_not_contains; [unfold n; rewrite u64_lit by lia; lia|].
    rewrite RefNodes.region_free_app in Hrf. apply andb_true_iff in Hrf. tauto. }
  rewrite Hmc, andb_false_r, Hrf.
  destruct eff as [r ws zs us cs ci]. destruct ws; [|reflexivity].
  destruct us; [|destruct (errno_ret_in mmap_errnos r); [destruct zs|]; reflexivity].
  destruct cs; [|reflexivity]. destruct ci; [|reflexivity].
  unfold mmap_model. reflexivity.
Qed.

Lemma srz_mmap_fixed_rw_free2 : forall regs (pc : word) mem rom model w (addr : word) (len : Z) (flags : word) KB,
  fetch_word segs pc = Some w -> is_ecall w = true ->
  m_halted model = None ->
  getr regs 17 = Z_to_bv 64 222 ->
  getr regs 10 = addr -> (bv_unsigned addr mod page_size = 0)%Z -> (0 < bv_unsigned addr)%Z ->
  getr regs 11 = Z_to_bv 64 len -> (0 < len)%Z ->
  (bv_unsigned addr + page_round_up_Z len <= alloc_top (m_vmmaps model))%Z ->
  getr regs 12 = Z_to_bv 64 3 -> getr regs 13 = flags -> mmap_flags_core flags = 50%Z ->
  getr regs 14 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 0 ->
  let nZ := page_round_up_Z len in let n := Z_to_bv 64 nZ in
  region_free (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) addr n = true ->
  mmap_noreserve_backed_ok flags model nZ = true ->
  srealizes segs (mkCfg (mkst (regupd regs 10 addr) (v_addi pc 4) (zfill addr n mem) rom)
                       (with_mmap_backing flags addr n (mmap_model addr n model))) KB ->
  srealizes segs (mkCfg (mkst regs pc mem rom) model) KB.
Proof.
  intros regs pc mem rom model w addr len flags KB HF HE Hh H17 H10 Hal Hpos H11 Hlen Hce H12 H13 Hcore H14 H15
         nZ n Hrf Hbk HB.
  eapply srz_sys_lazy; [exact Hh | exact HF | exact HE |].
  set (ms := epend regs pc mem rom (getr regs 17)).
  assert (Hno : bv_unsigned (getr regs 17) = 222%Z) by (rewrite H17; apply u64_lit; lia).
  pose proof (fun eff => mmap_fixed_rw_free_check ms (getr regs 17) model eff flags addr len Hno
                ltac:(unfold ms; rewrite ms_gpr_epend0; exact H10) Hal Hpos
                ltac:(unfold ms; rewrite ms_gpr_epend1; exact H11) Hlen Hce
                ltac:(unfold ms; rewrite ms_gpr_epend2; exact H12)
                ltac:(unfold ms; rewrite ms_gpr_epend3; exact H13) Hcore
                ltac:(unfold ms; rewrite ms_gpr_epend4; exact H14)
                ltac:(unfold ms; rewrite ms_gpr_epend5; exact H15) Hrf) as Hchk.
  cbv zeta in Hchk. fold nZ in Hchk. fold n in Hchk. rewrite Hbk in Hchk.
  destruct (mmap_fixed_gate_open (m_vmmaps model) addr len Hal Hpos Hlen Hce) as (_ & _ & _ & _ & _ & HnZ). fold nZ in HnZ.

  pose (effs := fun i : unit => match i with tt => mkEffectU addr [] [(addr, n)] [] [] [] end).
  pose (ms' := fun i : unit => match i with tt => with_mmap_backing flags addr n (mmap_model addr n model) end).
  apply (srz_conseq segs _ (t_alt (fun i : unit => KB))).
  - apply (srz_cases_m segs (mkCfg ms model) unit (fun i => mkCfg (advance_past_svc (apply_effect ms (effs i))) (ms' i))
             (fun _ => KB) tt).
    + assert (Ea : errno_ret_in mmap_errnos addr = false) by exact (fixed_not_errno5 model addr len Hlen Hce).
      apply (node_chk_ev_mat segs ms model (getr regs 17) unit effs ms' (fun _ => []) tt Hh eq_refl
             (ltac:(unfold injected_family_off; first [rewrite in_sysno_sys_input_fo, Hno | rewrite in_sysno_sys_input, Hno]; reflexivity))).
      * intros []; cbn [effs ms']; rewrite Hchk. cbn [eff_ret]. rewrite Ea, bv_eqb_refl, (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
      * intros []; cbn [effs eff_ret]. rewrite (refusal_b_mmap_fo segs ms model _ _ Hno). exact Ea.
      * intros [r ws zs us cs ci] m' evs Hc Er. rewrite (refusal_b_mmap_fo segs ms model _ _ Hno) in Er.
        cbn [eff_ret] in Er. rewrite Hchk in Hc. cbn [eff_ret] in Hc. rewrite Er in Hc.
        destruct ws; [|discriminate]. destruct us; [|discriminate].
        destruct cs; [|discriminate]. destruct ci; [|discriminate].
        destruct (bv_eqb r addr) eqn:Eb; [|discriminate].
        destruct (listNN_eqb zs [(addr, n)]) eqn:Hl; [|discriminate].
        apply bv_eqb_eq in Eb. apply listNN_eqb_eq in Hl. subst r zs. cbn [andb] in Hc. injection Hc as <- <-.
        exists tt. repeat split; reflexivity.
      * intros eff Hc. rewrite Hchk in Hc. revert Hc. destruct eff as [r ws zs us cs ci].
        destruct ws, zs, us, cs, ci; cbn [eff_ret]; split_ifs; intros Hc; discriminate Hc.
      * intros eff m' evs Hc. rewrite Hchk in Hc. revert Hc. destruct eff as [r ws zs us cs ci].
        destruct ws, zs, us, cs, ci; cbn [eff_ret]; split_ifs; intros Hc; try discriminate Hc;
          injection Hc as <- <-; halted_tac.
      * intros []; reflexivity.
    + intros []. cbn [effs ms']. unfold ms. rewrite adv_zeros1_epend. exact HB.
  - intros tr. unfold t_alt. split; [intros [_ H]; exact H | intros H; exists tt; exact H].
Qed.

Lemma mmap_fixed_none_free_check : forall ms x8 model eff flags (addr : word) (len : Z),
  bv_unsigned x8 = 222%Z ->
  ms_gpr ms 0 = addr -> (bv_unsigned addr mod page_size = 0)%Z -> (0 < bv_unsigned addr)%Z ->
  ms_gpr ms 1 = Z_to_bv 64 len -> (0 < len)%Z ->
  (bv_unsigned addr + page_round_up_Z len <= alloc_top (m_vmmaps model))%Z ->
  ms_gpr ms 2 = Z_to_bv 64 0 -> ms_gpr ms 3 = flags -> mmap_flags_core flags = 50%Z ->
  ms_gpr ms 4 = Z_to_bv 64 (-1) -> ms_gpr ms 5 = Z_to_bv 64 0 ->
  let nZ := page_round_up_Z len in let n := Z_to_bv 64 nZ in
  region_free (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) addr n = true ->
  check_syscall (sys_input segs ms x8) eff model
  = match eff with
    | mkEffectU r [] [] us [] [] =>
        if errno_ret_in mmap_errnos r
        then match us with [] => CheckOk model [] | _ => CheckReject end
        else if bv_eqb r addr && listNN_eqb us [(addr, n)]
        then CheckOk (with_mmap_backing flags addr n (noaccess_model addr n model)) []
        else CheckReject
    | _ => CheckReject
    end.
Proof.
  intros ms x8 model eff flags addr len Hno H0 Hal Hpos H1 Hlen Hce H2 H3 Hcore H4 H5 nZ n Hrf.
  destruct (mmap_fixed_gate_open (m_vmmaps model) addr len Hal Hpos Hlen Hce) as (G1 & G2 & G3 & G4 & Hlen' & HnZ).
  destruct (mmap_gates_core50 flags (Z_to_bv 64 0) Hcore) as (Gm & Gn & Gfn & _ & _).
  assert (Hu1 : bv_unsigned (ms_gpr ms 1) = len) by (rewrite H1; apply u64_lit; lia).
  assert (E1 : w_is0 (ms_gpr ms 1) = false).
  { unfold w_is0. apply bv_eqb_neq. intros E. apply (f_equal bv_unsigned) in E.
    rewrite Hu1 in E. change (bv_unsigned (Z_to_bv 64 0)) with 0%Z in E. lia. }
  rewrite (mmap_check segs ms x8 model eff Hno). unfold check_mmap.
  rewrite E1, H2, H3, H5, H0, Hu1, mmap_off_aligned_b_0, (mmap_anon_b_of_core flags _ Hcore eq_refl), Gm, Gn, Gfn. cbn [negb]. cbv beta iota zeta.
  rewrite G1, G2, G3, G4. fold nZ. fold n.
  assert (Hmc : map_contains (vm_maps (m_vmmaps model)) addr n = false).
  { apply region_free_not_contains; [unfold n; rewrite u64_lit by lia; lia|].
    rewrite RefNodes.region_free_app in Hrf. apply andb_true_iff in Hrf. tauto. }
  rewrite Hmc, andb_false_r, Hrf.
  destruct eff as [r ws zs us cs ci]. destruct ws; [|reflexivity].
  destruct zs; [|reflexivity].
  destruct cs; [|destruct (errno_ret_in mmap_errnos r); [destruct us|]; reflexivity].
  destruct ci; [|destruct (errno_ret_in mmap_errnos r); [destruct us|]; reflexivity].
  unfold noaccess_model. reflexivity.
Qed.

Lemma srz_mmap_fixed_none_free2 : forall regs (pc : word) mem rom model w (addr : word) (len : Z) (flags : word) KB,
  fetch_word segs pc = Some w -> is_ecall w = true ->
  m_halted model = None ->
  getr regs 17 = Z_to_bv 64 222 ->
  getr regs 10 = addr -> (bv_unsigned addr mod page_size = 0)%Z -> (0 < bv_unsigned addr)%Z ->
  getr regs 11 = Z_to_bv 64 len -> (0 < len)%Z ->
  (bv_unsigned addr + page_round_up_Z len <= alloc_top (m_vmmaps model))%Z ->
  getr regs 12 = Z_to_bv 64 0 -> getr regs 13 = flags -> mmap_flags_core flags = 50%Z ->
  getr regs 14 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 0 ->
  let nZ := page_round_up_Z len in let n := Z_to_bv 64 nZ in
  region_free (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) addr n = true ->
  srealizes segs (mkCfg (mkst (regupd regs 10 addr) (v_addi pc 4) (unfill addr n mem) rom)
                       (with_mmap_backing flags addr n (noaccess_model addr n model))) KB ->
  srealizes segs (mkCfg (mkst regs pc mem rom) model) KB.
Proof.
  intros regs pc mem rom model w addr len flags KB HF HE Hh H17 H10 Hal Hpos H11 Hlen Hce H12 H13 Hcore H14 H15
         nZ n Hrf HB.
  eapply srz_sys_lazy; [exact Hh | exact HF | exact HE |].
  set (ms := epend regs pc mem rom (getr regs 17)).
  assert (Hno : bv_unsigned (getr regs 17) = 222%Z) by (rewrite H17; apply u64_lit; lia).
  pose proof (fun eff => mmap_fixed_none_free_check ms (getr regs 17) model eff flags addr len Hno
                ltac:(unfold ms; rewrite ms_gpr_epend0; exact H10) Hal Hpos
                ltac:(unfold ms; rewrite ms_gpr_epend1; exact H11) Hlen Hce
                ltac:(unfold ms; rewrite ms_gpr_epend2; exact H12)
                ltac:(unfold ms; rewrite ms_gpr_epend3; exact H13) Hcore
                ltac:(unfold ms; rewrite ms_gpr_epend4; exact H14)
                ltac:(unfold ms; rewrite ms_gpr_epend5; exact H15) Hrf) as Hchk.
  cbv zeta in Hchk. fold nZ in Hchk. fold n in Hchk.
  destruct (mmap_fixed_gate_open (m_vmmaps model) addr len Hal Hpos Hlen Hce) as (_ & _ & _ & _ & _ & HnZ). fold nZ in HnZ.

  pose (effs := fun i : unit => match i with tt => mkEffectU addr [] [] [(addr, n)] [] [] end).
  pose (ms' := fun i : unit => match i with tt => with_mmap_backing flags addr n (noaccess_model addr n model) end).
  apply (srz_conseq segs _ (t_alt (fun i : unit => KB))).
  - apply (srz_cases_m segs (mkCfg ms model) unit (fun i => mkCfg (advance_past_svc (apply_effect ms (effs i))) (ms' i))
             (fun _ => KB) tt).
    + assert (Ea : errno_ret_in mmap_errnos addr = false) by exact (fixed_not_errno5 model addr len Hlen Hce).
      apply (node_chk_ev_mat segs ms model (getr regs 17) unit effs ms' (fun _ => []) tt Hh eq_refl
             (ltac:(unfold injected_family_off; first [rewrite in_sysno_sys_input_fo, Hno | rewrite in_sysno_sys_input, Hno]; reflexivity))).
      * intros []; cbn [effs ms']; rewrite Hchk. cbn [eff_ret]. rewrite Ea, bv_eqb_refl, (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
      * intros []; cbn [effs eff_ret]. rewrite (refusal_b_mmap_fo segs ms model _ _ Hno). exact Ea.
      * intros [r ws zs us cs ci] m' evs Hc Er. rewrite (refusal_b_mmap_fo segs ms model _ _ Hno) in Er.
        cbn [eff_ret] in Er. rewrite Hchk in Hc. cbn [eff_ret] in Hc. rewrite Er in Hc.
        destruct ws; [|discriminate]. destruct zs; [|discriminate].
        destruct cs; [|destruct us; discriminate]. destruct ci; [|destruct us; discriminate].
        destruct (bv_eqb r addr) eqn:Eb; [|discriminate].
        destruct (listNN_eqb us [(addr, n)]) eqn:Hl; [|discriminate].
        apply bv_eqb_eq in Eb. apply listNN_eqb_eq in Hl. subst r us. injection Hc as <- <-.
        exists tt. repeat split; reflexivity.
      * intros eff Hc. rewrite Hchk in Hc. revert Hc. destruct eff as [r ws zs us cs ci].
        destruct ws, zs, us, cs, ci; cbn [eff_ret]; split_ifs; intros Hc; discriminate Hc.
      * intros eff m' evs Hc. rewrite Hchk in Hc. revert Hc. destruct eff as [r ws zs us cs ci].
        destruct ws, zs, us, cs, ci; cbn [eff_ret]; split_ifs; intros Hc; try discriminate Hc;
          injection Hc as <- <-; halted_tac.
      * intros []; reflexivity.
    + intros []. cbn [effs ms']. unfold ms. rewrite adv_unmaps1_epend. exact HB.
  - intros tr. unfold t_alt. split; [intros [_ H]; exact H | intros H; exists tt; exact H].
Qed.

Lemma mmap_noreplace_rw_free_check : forall ms x8 model eff flags (addr : word) (len : Z),
  bv_unsigned x8 = 222%Z ->
  ms_gpr ms 0 = addr -> (bv_unsigned addr mod page_size = 0)%Z -> (0 < bv_unsigned addr)%Z ->
  ms_gpr ms 1 = Z_to_bv 64 len -> (0 < len)%Z ->
  (bv_unsigned addr + page_round_up_Z len <= alloc_top (m_vmmaps model))%Z ->
  ms_gpr ms 2 = Z_to_bv 64 3 -> ms_gpr ms 3 = flags -> mmap_flags_core flags = 1048610%Z ->
  ms_gpr ms 4 = Z_to_bv 64 (-1) -> ms_gpr ms 5 = Z_to_bv 64 0 ->
  let nZ := page_round_up_Z len in let n := Z_to_bv 64 nZ in
  region_free (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) addr n = true ->
  check_syscall (sys_input segs ms x8) eff model
  = match eff with
    | mkEffectU r [] zs [] [] [] =>
        if errno_ret_in mmap_errnos r
        then match zs with [] => CheckOk model [] | _ => CheckReject end
        else if bv_eqb r addr && listNN_eqb zs [(addr, n)] && mmap_noreserve_backed_ok flags model nZ
        then CheckOk (with_mmap_backing flags addr n (mmap_model addr n model)) []
        else CheckReject
    | _ => CheckReject
    end.
Proof.
  intros ms x8 model eff flags addr len Hno H0 Hal Hpos H1 Hlen Hce H2 H3 Hcore H4 H5 nZ n Hrf.
  destruct (mmap_fixed_gate_open (m_vmmaps model) addr len Hal Hpos Hlen Hce) as (G1 & G2 & G3 & G4 & Hlen' & HnZ).
  destruct (mmap_gates_core_nr flags (Z_to_bv 64 3) Hcore) as (Gm & Gn & Gfn & Gfr & _ & Gnn & Gnr).
  assert (Hu1 : bv_unsigned (ms_gpr ms 1) = len) by (rewrite H1; apply u64_lit; lia).
  assert (E1 : w_is0 (ms_gpr ms 1) = false).
  { unfold w_is0. apply bv_eqb_neq. intros E. apply (f_equal bv_unsigned) in E.
    rewrite Hu1 in E. change (bv_unsigned (Z_to_bv 64 0)) with 0%Z in E. lia. }
  rewrite (mmap_check segs ms x8 model eff Hno). unfold check_mmap.
  rewrite E1, H2, H3, H5, H0, Hu1, mmap_off_aligned_b_0, (mmap_anon_b_of_core flags _ Hcore eq_refl), Gm, Gn, Gfn, Gfr, Gnn, Gnr. cbn [negb]. cbv beta iota zeta.
  rewrite G1, G2, G3, G4. fold nZ. fold n.
  rewrite Hrf.
  destruct eff as [r ws zs us cs ci]. destruct ws; [|reflexivity].
  destruct us; [|destruct (errno_ret_in mmap_errnos r); [destruct zs|]; reflexivity].
  destruct cs; [|reflexivity]. destruct ci; [|reflexivity].
  destruct (errno_ret_in mmap_errnos r); [reflexivity|].
  destruct (bv_eqb r addr); [|reflexivity]. destruct (listNN_eqb zs [(addr, n)]); [|reflexivity]. cbn [andb].
  unfold mmap_model. reflexivity.
Qed.

Lemma srz_mmap_noreplace_rw_free2 : forall regs (pc : word) mem rom model w (addr : word) (len : Z) (flags : word) KB,
  fetch_word segs pc = Some w -> is_ecall w = true ->
  m_halted model = None ->
  getr regs 17 = Z_to_bv 64 222 ->
  getr regs 10 = addr -> (bv_unsigned addr mod page_size = 0)%Z -> (0 < bv_unsigned addr)%Z ->
  getr regs 11 = Z_to_bv 64 len -> (0 < len)%Z ->
  (bv_unsigned addr + page_round_up_Z len <= alloc_top (m_vmmaps model))%Z ->
  getr regs 12 = Z_to_bv 64 3 -> getr regs 13 = flags -> mmap_flags_core flags = 1048610%Z ->
  getr regs 14 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 0 ->
  let nZ := page_round_up_Z len in let n := Z_to_bv 64 nZ in
  region_free (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) addr n = true ->
  mmap_noreserve_backed_ok flags model nZ = true ->
  srealizes segs (mkCfg (mkst (regupd regs 10 addr) (v_addi pc 4) (zfill addr n mem) rom)
                       (with_mmap_backing flags addr n (mmap_model addr n model))) KB ->
  srealizes segs (mkCfg (mkst regs pc mem rom) model) KB.
Proof.
  intros regs pc mem rom model w addr len flags KB HF HE Hh H17 H10 Hal Hpos H11 Hlen Hce H12 H13 Hcore H14 H15
         nZ n Hrf Hbk HB.
  eapply srz_sys_lazy; [exact Hh | exact HF | exact HE |].
  set (ms := epend regs pc mem rom (getr regs 17)).
  assert (Hno : bv_unsigned (getr regs 17) = 222%Z) by (rewrite H17; apply u64_lit; lia).
  pose proof (fun eff => mmap_noreplace_rw_free_check ms (getr regs 17) model eff flags addr len Hno
                ltac:(unfold ms; rewrite ms_gpr_epend0; exact H10) Hal Hpos
                ltac:(unfold ms; rewrite ms_gpr_epend1; exact H11) Hlen Hce
                ltac:(unfold ms; rewrite ms_gpr_epend2; exact H12)
                ltac:(unfold ms; rewrite ms_gpr_epend3; exact H13) Hcore
                ltac:(unfold ms; rewrite ms_gpr_epend4; exact H14)
                ltac:(unfold ms; rewrite ms_gpr_epend5; exact H15) Hrf) as Hchk.
  cbv zeta in Hchk. fold nZ in Hchk. fold n in Hchk. rewrite Hbk in Hchk.
  destruct (mmap_fixed_gate_open (m_vmmaps model) addr len Hal Hpos Hlen Hce) as (_ & _ & _ & _ & _ & HnZ). fold nZ in HnZ.

  pose (effs := fun i : unit => match i with tt => mkEffectU addr [] [(addr, n)] [] [] [] end).
  pose (ms' := fun i : unit => match i with tt => with_mmap_backing flags addr n (mmap_model addr n model) end).
  apply (srz_conseq segs _ (t_alt (fun i : unit => KB))).
  - apply (srz_cases_m segs (mkCfg ms model) unit (fun i => mkCfg (advance_past_svc (apply_effect ms (effs i))) (ms' i))
             (fun _ => KB) tt).
    + assert (Ea : errno_ret_in mmap_errnos addr = false) by exact (fixed_not_errno5 model addr len Hlen Hce).
      apply (node_chk_ev_mat segs ms model (getr regs 17) unit effs ms' (fun _ => []) tt Hh eq_refl
             (ltac:(unfold injected_family_off; first [rewrite in_sysno_sys_input_fo, Hno | rewrite in_sysno_sys_input, Hno]; reflexivity))).
      * intros []; cbn [effs ms']; rewrite Hchk. cbn [eff_ret]. rewrite Ea, bv_eqb_refl, (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
      * intros []; cbn [effs eff_ret]. rewrite (refusal_b_mmap_fo segs ms model _ _ Hno). exact Ea.
      * intros [r ws zs us cs ci] m' evs Hc Er. rewrite (refusal_b_mmap_fo segs ms model _ _ Hno) in Er.
        cbn [eff_ret] in Er. rewrite Hchk in Hc. cbn [eff_ret] in Hc. rewrite Er in Hc.
        destruct ws; [|discriminate]. destruct us; [|discriminate].
        destruct cs; [|discriminate]. destruct ci; [|discriminate].
        destruct (bv_eqb r addr) eqn:Eb; [|discriminate].
        destruct (listNN_eqb zs [(addr, n)]) eqn:Hl; [|discriminate].
        apply bv_eqb_eq in Eb. apply listNN_eqb_eq in Hl. subst r zs. cbn [andb] in Hc. injection Hc as <- <-.
        exists tt. repeat split; reflexivity.
      * intros eff Hc. rewrite Hchk in Hc. revert Hc. destruct eff as [r ws zs us cs ci].
        destruct ws, zs, us, cs, ci; cbn [eff_ret]; split_ifs; intros Hc; discriminate Hc.
      * intros eff m' evs Hc. rewrite Hchk in Hc. revert Hc. destruct eff as [r ws zs us cs ci].
        destruct ws, zs, us, cs, ci; cbn [eff_ret]; split_ifs; intros Hc; try discriminate Hc;
          injection Hc as <- <-; halted_tac.
      * intros []; reflexivity.
    + intros []. cbn [effs ms']. unfold ms. rewrite adv_zeros1_epend. exact HB.
  - intros tr. unfold t_alt. split; [intros [_ H]; exact H | intros H; exists tt; exact H].
Qed.

Lemma mmap_noreplace_none_free_check : forall ms x8 model eff flags (addr : word) (len : Z),
  bv_unsigned x8 = 222%Z ->
  ms_gpr ms 0 = addr -> (bv_unsigned addr mod page_size = 0)%Z -> (0 < bv_unsigned addr)%Z ->
  ms_gpr ms 1 = Z_to_bv 64 len -> (0 < len)%Z ->
  (bv_unsigned addr + page_round_up_Z len <= alloc_top (m_vmmaps model))%Z ->
  ms_gpr ms 2 = Z_to_bv 64 0 -> ms_gpr ms 3 = flags -> mmap_flags_core flags = 1048610%Z ->
  ms_gpr ms 4 = Z_to_bv 64 (-1) -> ms_gpr ms 5 = Z_to_bv 64 0 ->
  let nZ := page_round_up_Z len in let n := Z_to_bv 64 nZ in
  region_free (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) addr n = true ->
  check_syscall (sys_input segs ms x8) eff model
  = match eff with
    | mkEffectU r [] [] us [] [] =>
        if errno_ret_in mmap_errnos r
        then match us with [] => CheckOk model [] | _ => CheckReject end
        else if bv_eqb r addr && listNN_eqb us [(addr, n)]
        then CheckOk (with_mmap_backing flags addr n (noaccess_model addr n model)) []
        else CheckReject
    | _ => CheckReject
    end.
Proof.
  intros ms x8 model eff flags addr len Hno H0 Hal Hpos H1 Hlen Hce H2 H3 Hcore H4 H5 nZ n Hrf.
  destruct (mmap_fixed_gate_open (m_vmmaps model) addr len Hal Hpos Hlen Hce) as (G1 & G2 & G3 & G4 & Hlen' & HnZ).
  destruct (mmap_gates_core_nr flags (Z_to_bv 64 0) Hcore) as (Gm & Gn & Gfn & Gfr & Gnn & _ & _).
  assert (Hu1 : bv_unsigned (ms_gpr ms 1) = len) by (rewrite H1; apply u64_lit; lia).
  assert (E1 : w_is0 (ms_gpr ms 1) = false).
  { unfold w_is0. apply bv_eqb_neq. intros E. apply (f_equal bv_unsigned) in E.
    rewrite Hu1 in E. change (bv_unsigned (Z_to_bv 64 0)) with 0%Z in E. lia. }
  rewrite (mmap_check segs ms x8 model eff Hno). unfold check_mmap.
  rewrite E1, H2, H3, H5, H0, Hu1, mmap_off_aligned_b_0, (mmap_anon_b_of_core flags _ Hcore eq_refl), Gm, Gn, Gfn, Gfr, Gnn. cbn [negb]. cbv beta iota zeta.
  rewrite G1, G2, G3, G4. fold nZ. fold n.
  rewrite Hrf.
  destruct eff as [r ws zs us cs ci]. destruct ws; [|reflexivity].
  destruct zs; [|reflexivity].
  destruct cs; [|destruct (errno_ret_in mmap_errnos r); [destruct us|]; reflexivity].
  destruct ci; [|destruct (errno_ret_in mmap_errnos r); [destruct us|]; reflexivity].
  unfold noaccess_model. reflexivity.
Qed.

Lemma srz_mmap_noreplace_none_free2 : forall regs (pc : word) mem rom model w (addr : word) (len : Z) (flags : word) KB,
  fetch_word segs pc = Some w -> is_ecall w = true ->
  m_halted model = None ->
  getr regs 17 = Z_to_bv 64 222 ->
  getr regs 10 = addr -> (bv_unsigned addr mod page_size = 0)%Z -> (0 < bv_unsigned addr)%Z ->
  getr regs 11 = Z_to_bv 64 len -> (0 < len)%Z ->
  (bv_unsigned addr + page_round_up_Z len <= alloc_top (m_vmmaps model))%Z ->
  getr regs 12 = Z_to_bv 64 0 -> getr regs 13 = flags -> mmap_flags_core flags = 1048610%Z ->
  getr regs 14 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 0 ->
  let nZ := page_round_up_Z len in let n := Z_to_bv 64 nZ in
  region_free (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) addr n = true ->
  srealizes segs (mkCfg (mkst (regupd regs 10 addr) (v_addi pc 4) (unfill addr n mem) rom)
                       (with_mmap_backing flags addr n (noaccess_model addr n model))) KB ->
  srealizes segs (mkCfg (mkst regs pc mem rom) model) KB.
Proof.
  intros regs pc mem rom model w addr len flags KB HF HE Hh H17 H10 Hal Hpos H11 Hlen Hce H12 H13 Hcore H14 H15
         nZ n Hrf HB.
  eapply srz_sys_lazy; [exact Hh | exact HF | exact HE |].
  set (ms := epend regs pc mem rom (getr regs 17)).
  assert (Hno : bv_unsigned (getr regs 17) = 222%Z) by (rewrite H17; apply u64_lit; lia).
  pose proof (fun eff => mmap_noreplace_none_free_check ms (getr regs 17) model eff flags addr len Hno
                ltac:(unfold ms; rewrite ms_gpr_epend0; exact H10) Hal Hpos
                ltac:(unfold ms; rewrite ms_gpr_epend1; exact H11) Hlen Hce
                ltac:(unfold ms; rewrite ms_gpr_epend2; exact H12)
                ltac:(unfold ms; rewrite ms_gpr_epend3; exact H13) Hcore
                ltac:(unfold ms; rewrite ms_gpr_epend4; exact H14)
                ltac:(unfold ms; rewrite ms_gpr_epend5; exact H15) Hrf) as Hchk.
  cbv zeta in Hchk. fold nZ in Hchk. fold n in Hchk.
  destruct (mmap_fixed_gate_open (m_vmmaps model) addr len Hal Hpos Hlen Hce) as (_ & _ & _ & _ & _ & HnZ). fold nZ in HnZ.

  pose (effs := fun i : unit => match i with tt => mkEffectU addr [] [] [(addr, n)] [] [] end).
  pose (ms' := fun i : unit => match i with tt => with_mmap_backing flags addr n (noaccess_model addr n model) end).
  apply (srz_conseq segs _ (t_alt (fun i : unit => KB))).
  - apply (srz_cases_m segs (mkCfg ms model) unit (fun i => mkCfg (advance_past_svc (apply_effect ms (effs i))) (ms' i))
             (fun _ => KB) tt).
    + assert (Ea : errno_ret_in mmap_errnos addr = false) by exact (fixed_not_errno5 model addr len Hlen Hce).
      apply (node_chk_ev_mat segs ms model (getr regs 17) unit effs ms' (fun _ => []) tt Hh eq_refl
             (ltac:(unfold injected_family_off; first [rewrite in_sysno_sys_input_fo, Hno | rewrite in_sysno_sys_input, Hno]; reflexivity))).
      * intros []; cbn [effs ms']; rewrite Hchk. cbn [eff_ret]. rewrite Ea, bv_eqb_refl, (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
      * intros []; cbn [effs eff_ret]. rewrite (refusal_b_mmap_fo segs ms model _ _ Hno). exact Ea.
      * intros [r ws zs us cs ci] m' evs Hc Er. rewrite (refusal_b_mmap_fo segs ms model _ _ Hno) in Er.
        cbn [eff_ret] in Er. rewrite Hchk in Hc. cbn [eff_ret] in Hc. rewrite Er in Hc.
        destruct ws; [|discriminate]. destruct zs; [|discriminate].
        destruct cs; [|destruct us; discriminate]. destruct ci; [|destruct us; discriminate].
        destruct (bv_eqb r addr) eqn:Eb; [|discriminate].
        destruct (listNN_eqb us [(addr, n)]) eqn:Hl; [|discriminate].
        apply bv_eqb_eq in Eb. apply listNN_eqb_eq in Hl. subst r us. injection Hc as <- <-.
        exists tt. repeat split; reflexivity.
      * intros eff Hc. rewrite Hchk in Hc. revert Hc. destruct eff as [r ws zs us cs ci].
        destruct ws, zs, us, cs, ci; cbn [eff_ret]; split_ifs; intros Hc; discriminate Hc.
      * intros eff m' evs Hc. rewrite Hchk in Hc. revert Hc. destruct eff as [r ws zs us cs ci].
        destruct ws, zs, us, cs, ci; cbn [eff_ret]; split_ifs; intros Hc; try discriminate Hc;
          injection Hc as <- <-; halted_tac.
      * intros []; reflexivity.
    + intros []. cbn [effs ms']. unfold ms. rewrite adv_unmaps1_epend. exact HB.
  - intros tr. unfold t_alt. split; [intros [_ H]; exact H | intros H; exists tt; exact H].
Qed.

Lemma srz_mprotect2 : forall regs (pc : word) mem rom model w (addr : word) (len : Z) KB,
  fetch_word segs pc = Some w -> is_ecall w = true ->
  m_halted model = None ->
  getr regs 17 = Z_to_bv 64 226 ->
  getr regs 10 = addr -> (bv_unsigned addr mod page_size = 0)%Z ->
  getr regs 11 = Z_to_bv 64 len -> (0 < len)%Z ->
  (bv_unsigned addr + page_round_up_Z len < two_pow_64)%Z ->
  getr regs 12 = Z_to_bv 64 3 ->
  let n := Z_to_bv 64 (page_round_up_Z len) in
  region_free (vdso_reserved (m_kernel model) (vdso_top (m_vmmaps model))) addr n = true ->
  map_contains (vm_noaccess (m_vmmaps model)) addr n = true ->
  map_contains (vm_maps (m_vmmaps model)) addr n = true ->
  mprotect_budget_ok model addr n = true ->
  srealizes segs (mkCfg (mkst (regupd regs 10 (Z_to_bv 64 0)) (v_addi pc 4) (zfill addr n mem) rom)
                       (mprotect_model addr n model)) KB ->
  srealizes segs (mkCfg (mkst regs pc mem rom) model) KB.
Proof.
  intros regs pc mem rom model w addr len KB HF HE Hh H17 H10 Hal H11 Hlen Hnw H12 n Hvd Hna Hma Hbud HB.
  eapply srz_sys_lazy; [exact Hh | exact HF | exact HE |].
  set (ms := epend regs pc mem rom (getr regs 17)).
  assert (Hno : bv_unsigned (getr regs 17) = 226%Z) by (rewrite H17; apply u64_lit; lia).
  pose proof (fun eff => mprotect_check segs ms (getr regs 17) model eff addr len Hno
                           ltac:(unfold ms; rewrite ms_gpr_epend0; exact H10) Hal
                           ltac:(unfold ms; rewrite ms_gpr_epend1; exact H11) Hlen Hnw
                           ltac:(unfold ms; rewrite ms_gpr_epend2; exact H12) Hvd Hna Hma) as Hchk.
  cbv zeta in Hchk. fold n in Hchk. rewrite Hbud in Hchk.

  pose (effs := fun i : unit => match i with tt => mkEffectU (Z_to_bv 64 0) [] [(addr, n)] [] [] [] end).
  pose (ms' := fun i : unit => match i with tt => mprotect_model addr n model end).
  apply (srz_conseq segs _ (t_alt (fun i : unit => KB))).
  - apply (srz_cases_m segs (mkCfg ms model) unit (fun i => mkCfg (advance_past_svc (apply_effect ms (effs i))) (ms' i))
             (fun _ => KB) tt).
    + assert (Ez0 : errno_ret_in mprotect_errnos (Z_to_bv 64 0) = false) by reflexivity.
      apply (node_chk_ev_mat segs ms model (getr regs 17) unit effs ms' (fun _ => []) tt Hh eq_refl
             (ltac:(unfold injected_family_off; first [rewrite in_sysno_sys_input_fo, Hno | rewrite in_sysno_sys_input, Hno]; reflexivity))).
      * intros []; cbn [effs ms']; rewrite Hchk. cbn [eff_ret]. rewrite Ez0. unfold w_is0. rewrite bv_eqb_refl. rewrite (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
      * intros []; cbn [effs eff_ret]. rewrite (refusal_b_mprotect_fo segs ms model _ _ Hno). exact Ez0.
      * intros [r ws zs us cs ci] m' evs Hc Er. rewrite (refusal_b_mprotect_fo segs ms model _ _ Hno) in Er.
        cbn [eff_ret] in Er. rewrite Hchk in Hc. cbn [eff_ret] in Hc. rewrite Er in Hc.
        destruct ws; [|discriminate]. destruct us; [|discriminate].
        destruct cs; [|discriminate]. destruct ci; [|discriminate].
        cbn [andb] in Hc. destruct (w_is0 r) eqn:E0; [|discriminate].
        destruct (listNN_eqb zs [(addr, n)]) eqn:Hl; [|discriminate].
        apply listNN_eqb_eq in Hl. subst zs. injection Hc as <- <-.
        unfold w_is0 in E0. apply bv_eqb_eq in E0. subst r.
        exists tt. repeat split; reflexivity.
      * intros eff Hc. rewrite Hchk in Hc. revert Hc. destruct eff as [r ws zs us cs ci].
        destruct ws, zs, us, cs, ci; cbn [eff_ret]; split_ifs; intros Hc; discriminate Hc.
      * intros eff m' evs Hc. rewrite Hchk in Hc. revert Hc. destruct eff as [r ws zs us cs ci].
        destruct ws, zs, us, cs, ci; cbn [eff_ret]; split_ifs; intros Hc; try discriminate Hc;
          injection Hc as <- <-; halted_tac.
      * intros []; reflexivity.
    + intros []. cbn [effs ms']. unfold ms. rewrite adv_zeros1_epend. exact HB.
  - intros tr. unfold t_alt. split; [intros [_ H]; exact H | intros H; exists tt; exact H].
Qed.

End OurSpecNodes2.

Lemma page_base_aligned' : forall p : word, bv_unsigned p mod 4096 = 0 -> page_base p = p.
Proof.
  intros p Hp. unfold page_base, page_base_of, page_size. apply bv_eq. pose proof (u64_range p).
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
  rewrite u64_lit; lia.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma iv_subtract_contained : forall (a sz : word) lo hi,
  bv_unsigned a <= lo -> hi <= bv_unsigned a + bv_unsigned sz -> lo <= hi ->
  iv_subtract a sz lo hi
  = (if bv_unsigned a <? lo then [(a, Z_to_bv 64 (lo - bv_unsigned a))] else [])
    ++ (if hi <? bv_unsigned a + bv_unsigned sz then [(Z_to_bv 64 hi, Z_to_bv 64 (bv_unsigned a + bv_unsigned sz - hi))] else []).
Proof.
  intros a sz lo hi H1 H2 H3. unfold iv_subtract.
  rewrite Z.min_r by lia. rewrite Z.max_r by lia. reflexivity.
Qed.

Lemma map_replace_entry : forall (f : amap -> word * word) l m pcs,
  map f (replace_entry l m pcs) = flat_map (fun m' => if amap_eqb m' m then map f pcs else [f m']) l.
Proof.
  intros f l m pcs. unfold replace_entry. rewrite flat_map_concat_map, concat_map, map_map, <- flat_map_concat_map.
  apply flat_map_ext. intros m'. destruct (amap_eqb m' m); reflexivity.
Qed.

Lemma maps_subtract_map_replace : forall (f : amap -> word * word) l m pcs lo hi,
  (forall m', In m' l -> amap_eqb m' m = false -> iv_subtract (fst (f m')) (snd (f m')) lo hi = [f m']) ->
  (forall m', In m' l -> amap_eqb m' m = true -> iv_subtract (fst (f m')) (snd (f m')) lo hi = map f pcs) ->
  maps_subtract (map f l) lo hi = map f (replace_entry l m pcs).
Proof.
  intros f l m pcs lo hi Hout Hin. rewrite map_replace_entry.
  induction l as [|m' l IH]; [reflexivity|]. cbn [map flat_map maps_subtract].
  destruct (f m') as [a sz] eqn:Ef. cbn [maps_subtract].
  rewrite (IH ltac:(intros x Hx; apply Hout; right; exact Hx) ltac:(intros x Hx; apply Hin; right; exact Hx)). f_equal.
  destruct (amap_eqb m' m) eqn:Heq.
  - rewrite <- (Hin m' (or_introl eq_refl) Heq), Ef. reflexivity.
  - pose proof (Hout m' (or_introl eq_refl) Heq) as X. rewrite Ef in X. cbn [fst snd] in X. exact X.
Qed.

Lemma in_replace_entry : forall l m pcs m',
  In m' (replace_entry l m pcs) -> (In m' l /\ m' <> m) \/ (In m l /\ In m' pcs).
Proof.
  intros l m pcs m' H. unfold replace_entry in H. apply in_flat_map in H as (m0 & Hm0 & Hin).
  destruct (amap_eqb m0 m) eqn:He.
  - apply APS.amap_eqb_eq in He. subst m0. right. auto.
  - destruct Hin as [<-|[]]. left. split; [exact Hm0|]. intros ->. rewrite amap_eqb_refl in He. discriminate.
Qed.

Lemma maps_subtract_in_pieces : forall l (b s : word) lo hi q,
  In (b, s) l -> In q (iv_subtract b s lo hi) -> In q (maps_subtract l lo hi).
Proof.
  induction l as [|[a sz] l IH]; intros b s lo hi q Hin Hq; [destruct Hin|].
  cbn [maps_subtract]. apply in_app_iff. destruct Hin as [Heq|Hin].
  - injection Heq as -> ->. left. exact Hq.
  - right. eapply IH; eassumption.
Qed.

Lemma seps_app_intro : forall l1 l2,
  seps l1 -> seps l2 -> (forall p q, In p l1 -> In q l2 -> iv_disjoint p q) -> seps (l1 ++ l2).
Proof.
  induction l1 as [|p l1 IH]; intros l2 H1 H2 H12; [exact H2|].
  inversion H1 as [|p' l' Hf Hl]; subst. cbn [app]. constructor.
  - apply Forall_app. split; [exact Hf|]. apply Forall_forall. intros q Hq. apply H12; [left; reflexivity | exact Hq].
  - apply IH; [exact Hl | exact H2 |]. intros a b Ha Hb. apply H12; [right; exact Ha | exact Hb].
Qed.

Lemma seps_iv_subtract : forall (a sz : word) lo hi,
  iv_wf (a, sz) -> lo <= hi -> seps (iv_subtract a sz lo hi).
Proof.
  intros a sz lo hi Hwf Hlh. unfold iv_wf, B, S in Hwf. cbn [fst snd] in Hwf.
  pose proof (u64_range a) as Ra. pose proof (u64_range sz) as Rs. unfold iv_subtract.
  assert (S1 : forall p : word * word, seps [p]) by (intros p; apply seps_cons; [apply Forall_nil | apply seps_nil]).
  destruct (Z.ltb_spec (bv_unsigned a) lo); destruct (Z.ltb_spec hi (bv_unsigned a + bv_unsigned sz)); cbn [app];
    try apply S1; try apply seps_nil.
  apply seps_cons; [|apply S1]. apply Forall_cons; [|apply Forall_nil].
  unfold iv_disjoint. cbn [fst snd]. rewrite !u64_lit by lia. left. lia.
Qed.

Lemma seps_maps_subtract : forall l lo hi,
  seps l -> ivs_wf l -> lo <= hi -> seps (maps_subtract l lo hi).
Proof.
  induction l as [|[a sz] l IH]; intros lo hi Hs Hwf Hlh; [constructor|].
  apply ivs_wf_cons_inv in Hwf as [Ha Hl]. inversion Hs as [|p' l' Hf Htl]; subst.
  cbn [maps_subtract]. apply seps_app_intro; [apply seps_iv_subtract; assumption | apply IH; assumption |].
  intros p q Hp Hq.
  destruct (iv_subtract_pieces a sz lo hi p Ha Hp) as (P1 & P2 & P3).
  destruct (maps_subtract_pieces l lo hi q Hl Hq) as (r & Hr & Q1 & Q2 & Q3).
  pose proof (proj1 (Forall_forall _ _) Hf r Hr) as D. unfold iv_disjoint in *. cbn [fst snd] in *. lia.
Qed.

Lemma iv_subtract_bounds : forall (a sz : word) lo hi q (il ih ce : Z),
  lo mod 4096 = 0 -> hi mod 4096 = 0 ->
  0 < bv_unsigned sz -> bv_unsigned a mod 4096 = 0 -> bv_unsigned sz mod 4096 = 0 ->
  0 < bv_unsigned a -> (bv_unsigned a + bv_unsigned sz <= il \/ ih <= bv_unsigned a) ->
  bv_unsigned a + bv_unsigned sz <= ce -> ce <= 2 ^ 64 ->
  In q (iv_subtract a sz lo hi) ->
  0 < bv_unsigned (snd q) /\ bv_unsigned (fst q) mod 4096 = 0 /\ bv_unsigned (snd q) mod 4096 = 0
  /\ 0 < bv_unsigned (fst q) /\ (bv_unsigned (fst q) + bv_unsigned (snd q) <= il \/ ih <= bv_unsigned (fst q))
  /\ bv_unsigned (fst q) + bv_unsigned (snd q) <= ce.
Proof.
  intros a sz lo hi q il ih ce Hlo Hhi Hsz Hal Hszl Hpos Hih Hce Hce64 Hq.
  pose proof (u64_range a) as Ra. pose proof (u64_range sz) as Rs.
  unfold iv_subtract in Hq. apply in_app_iff in Hq as [Hq|Hq].
  - destruct (Z.ltb_spec (bv_unsigned a) lo); [|destruct Hq]. destruct Hq as [<-|[]]. cbn [fst snd].
    rewrite u64_lit by lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    destruct (Z.le_gt_cases (bv_unsigned sz) (lo - bv_unsigned a)); [rewrite Z.min_l by lia | rewrite Z.min_r by lia]; repeat split; try lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
  - destruct (Z.ltb_spec hi (bv_unsigned a + bv_unsigned sz)); [|destruct Hq]. destruct Hq as [<-|[]]. cbn [fst snd].
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    destruct (Z.le_gt_cases hi (bv_unsigned a)); [rewrite !Z.max_l by lia | rewrite !Z.max_r by lia]; rewrite !u64_lit by lia; repeat split; try lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma maps_subtract_bounds : forall l lo hi (il ih ce : Z),
  lo mod 4096 = 0 -> hi mod 4096 = 0 -> ce <= 2 ^ 64 ->
  Forall (fun iv => 0 < bv_unsigned (snd iv) /\ bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0
                    /\ 0 < bv_unsigned (fst iv) /\ (bv_unsigned (fst iv) + bv_unsigned (snd iv) <= il \/ ih <= bv_unsigned (fst iv))
                    /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= ce) l ->
  Forall (fun iv => 0 < bv_unsigned (snd iv) /\ bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0
                    /\ 0 < bv_unsigned (fst iv) /\ (bv_unsigned (fst iv) + bv_unsigned (snd iv) <= il \/ ih <= bv_unsigned (fst iv))
                    /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= ce) (maps_subtract l lo hi).
Proof.
  induction l as [|[a sz] l IH]; intros lo hi il ih ce Hlo Hhi Hce HB; [constructor|].
  apply Forall_cons_iff in HB as [(B1 & B2 & B3 & B0 & B4 & B5) HBl]. cbn [fst snd] in B1, B2, B3, B0, B4, B5.
  cbn [maps_subtract]. apply Forall_app. split; [|apply IH; assumption].
  apply Forall_forall. intros q Hq. exact (iv_subtract_bounds a sz lo hi q il ih ce Hlo Hhi B1 B2 B3 B0 B4 B5 Hce Hq).
Qed.

Lemma sum_sizes_maps_subtract_le : forall l lo hi, ivs_wf l -> lo <= hi -> sum_sizes (maps_subtract l lo hi) <= sum_sizes l.
Proof.
  intros l lo hi Hwf Hlh. rewrite !sum_sizes_live, !live_bytes_sum_count.
  rewrite (proj1 (proj2 (maps_subtract_sem l lo hi Hwf Hlh))). apply sum_count_mono. intros; reflexivity.
Qed.

Lemma ledger_split_maps_subtract : forall l lo hi K Y, ivs_wf l -> ledger_split l K Y -> ledger_split (maps_subtract l lo hi) K Y.
Proof.
  intros l lo hi K Y Hwf H b s Hin. destruct (maps_subtract_pieces l lo hi (b, s) Hwf Hin) as ([b' s'] & Hr & R1 & R2 & _).
  cbn [fst snd] in R1, R2. destruct (H b' s' Hr); lia.
Qed.

Lemma replace_entry_notin : forall ms m pcs, ~ In m ms -> replace_entry ms m pcs = ms.
Proof.
  intros ms m pcs H. induction ms as [|h t IH]; [reflexivity|]. unfold replace_entry in *. cbn [flat_map].
  destruct (amap_eqb h m) eqn:He.
  - apply APS.amap_eqb_eq in He. subst h. exfalso. apply H. left. reflexivity.
  - cbn [app]. f_equal. apply IH. intros Hin. apply H. right. exact Hin.
Qed.

Lemma maps_subtract_disjoint_id : forall l lo hi,
  lo < hi ->
  (forall iv, In iv l -> 0 < bv_unsigned (snd iv) /\ (bv_unsigned (fst iv) + bv_unsigned (snd iv) <= lo \/ hi <= bv_unsigned (fst iv))) ->
  maps_subtract l lo hi = l.
Proof.
  intros l lo hi Hlh H. induction l as [|[a sz] l IH]; [reflexivity|]. cbn [maps_subtract].
  destruct (H (a, sz) (or_introl eq_refl)) as [P D]. cbn [fst snd] in P, D.
  rewrite (iv_subtract_disjoint a sz lo hi Hlh P D). cbn [app]. f_equal. apply IH. intros iv Hiv. apply H. right. exact Hiv.
Qed.

Lemma maps_match_app_pcs : forall E pcs ms l,
  (forall pc, In pc pcs -> is_fog pc = false) -> maps_match E ms l ->
  maps_match E (pcs ++ ms) (map (amap_den E) pcs ++ l).
Proof.
  intros E pcs ms l Hpf HM. induction pcs as [|pc pcs IH]; [exact HM|]. cbn [app map maps_match].
  rewrite (Hpf pc (or_introl eq_refl)). exists (map (amap_den E) pcs ++ l). split; [reflexivity|].
  apply IH. intros x Hx. apply Hpf. right. exact Hx.
Qed.

Lemma maps_match_subtract : forall E ms l m pcs lo hi,
  maps_match E ms l -> seps l -> (forall iv, In iv l -> 0 < bv_unsigned (snd iv)) ->
  In m ms -> is_fog m = false -> lo < hi ->
  bv_unsigned (edenot E (am_base m)) <= lo -> hi <= bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m)) ->
  map (amap_den E) pcs = iv_subtract (edenot E (am_base m)) (edenot E (am_len m)) lo hi ->
  (forall pc, In pc pcs -> is_fog pc = false) ->
  maps_match E (replace_entry ms m pcs) (maps_subtract l lo hi).
Proof.
  intros E ms. induction ms as [|h t IH]; intros l m pcs lo hi HM Hs Hpos Hm Hf Hlh Hc1 Hc2 Hpcs Hpf; [destruct Hm|].
  cbn [maps_match] in HM. unfold replace_entry. cbn [flat_map]. fold (replace_entry t m pcs).
  destruct (is_fog h) eqn:Hfh.
  - assert (He : amap_eqb h m = false).
    { destruct (amap_eqb h m) eqn:He; [|reflexivity]. apply APS.amap_eqb_eq in He. subst h. congruence. }
    rewrite He. cbn [app maps_match]. rewrite Hfh.
    assert (Hmt : In m t) by (destruct Hm as [<-|Hm]; [congruence | exact Hm]).
    destruct HM as [HM | ([a sz] & l' & -> & Hsz & HM)].
    + left. eapply IH; eassumption.
    + right. inversion Hs as [|p l0 Hfa Hl]; subst. cbn [maps_subtract].
      pose proof (proj1 (Forall_forall _ _) Hfa (amap_den E m) (maps_match_In E t l' m HM Hmt Hf)) as D.
      unfold iv_disjoint, amap_den in D. cbn [fst snd] in D.
      rewrite (iv_subtract_disjoint a sz lo hi Hlh (Hpos (a, sz) (or_introl eq_refl)) ltac:(lia)). cbn [app].
      exists (a, sz), (maps_subtract l' lo hi). split; [reflexivity|]. split; [exact Hsz|].
      eapply IH; try eassumption. intros iv Hiv. apply Hpos. right. exact Hiv.
  - destruct HM as (l' & -> & HM). inversion Hs as [|p l0 Hfa Hl]; subst.
    unfold amap_den at 1. cbn [maps_subtract].
    destruct (amap_eqb h m) eqn:He.
    + apply APS.amap_eqb_eq in He. subst h.
      assert (Hnot : ~ In m t).
      { intros Hmt. pose proof (proj1 (Forall_forall _ _) Hfa (amap_den E m) (maps_match_In E t l' m HM Hmt Hf)) as D.
        pose proof (Hpos (amap_den E m) (or_introl eq_refl)) as P. unfold iv_disjoint, amap_den in D, P. cbn [fst snd] in D, P. lia. }
      rewrite (replace_entry_notin t m pcs Hnot). rewrite <- Hpcs.
      rewrite (maps_subtract_disjoint_id l' lo hi Hlh).
      2:{ intros iv Hiv. split; [apply Hpos; right; exact Hiv|].
          pose proof (proj1 (Forall_forall _ _) Hfa iv Hiv) as D. unfold iv_disjoint, amap_den in D. cbn [fst snd] in D. lia. }
      apply maps_match_app_pcs; [exact Hpf | exact HM].
    + assert (Hmt : In m t) by (destruct Hm as [<-|Hm]; [rewrite amap_eqb_refl in He; discriminate | exact Hm]).
      pose proof (proj1 (Forall_forall _ _) Hfa (amap_den E m) (maps_match_In E t l' m HM Hmt Hf)) as D.
      unfold iv_disjoint, amap_den in D. cbn [fst snd] in D.
      pose proof (Hpos _ (or_introl eq_refl)) as P. unfold amap_den in P. cbn [snd] in P.
      rewrite (iv_subtract_disjoint (edenot E (am_base h)) (edenot E (am_len h)) lo hi Hlh P ltac:(lia)). cbn [app maps_match]. rewrite Hfh.
      exists (maps_subtract l' lo hi). split; [reflexivity|].
      eapply IH; try eassumption. intros iv Hiv. apply Hpos. right. exact Hiv.
Qed.

Definition hull_cover (SEGS : list Segment) (A : atable) : Prop :=
  img_lo A < img_hi A /\ forall z, img_lo A <= z < img_hi A ->
  exists iv, In iv (segments_reserved SEGS) /\ bv_unsigned (fst iv) <= z < bv_unsigned (fst iv) + bv_unsigned (snd iv).

Section Nodes.
Variable SEGS : list Segment.
(* SEGS is the checker's list; the run reads SEGS ++ VSEGS *)
Variable VSEGS : list Segment.
Variable A : atable.
Variable nx0 : nat.                      Variable LIMIT : Z.
Variable SINV : env -> (word -> option byte) -> Prop.
Variable argH : env -> word -> bool.     Variable FS0 : Fs.Fs.
Hypothesis SEGS_wx : wx_segs_nowrap SEGS.
Hypothesis SEGS_in_hull : forall a : word, in_hull A (bv_unsigned a) = false -> find_segment SEGS (bv_unsigned a) 1 = None.
Hypothesis RES_len : res_len_ok SEGS A.
Hypothesis RES_hull : Forall (fun iv => img_lo A <= bv_unsigned (fst iv) /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= img_hi A)
                             (segments_reserved SEGS).
Hypothesis HULL_ok : hull_ok A.                  Hypothesis SHADOW_ok : shadow_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Hypothesis argH_agree : forall E E' (a : word), env_agree nx0 E E' -> argH E a = argH E' a.
Hypothesis SINV_frame : forall E M M', (forall a, argH E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
Hypothesis SINV_agree : forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M.

Hypothesis HULL_cover : hull_cover SEGS A.

#[local] Notation CSOK := (APS.cs_ok SEGS A nx0 LIMIT SINV argH FS0).
#[local] Notation HID := (APS.hid A argH).
#[local] Notation VIS := (APS.vis A).
#[local] Notation MR := (APS.Mr A argH).
#[local] Notation ALLOW := (APS.allowA A).
#[local] Notation cfg := (cfg_of (SEGS ++ VSEGS)).

Let HS : nat -> option acs := fun _ => None.
Let XN : nat -> list expr -> acs -> option acs := fun _ _ _ => None.
Let XE : nat -> list expr -> acs -> option (Z * list spiece * acs) := fun _ _ _ => None.
Let XB : nat -> list expr -> acs -> option (acs * acs) := fun _ _ _ => None.
Let RES_len' : length (segments_reserved SEGS) = n_res A := RES_len.
Let HULL_ok' : 0 <= img_lo A /\ img_lo A mod 4096 = 0 /\ img_hi A mod 4096 = 0 /\ img_hi A <= KHI := HULL_ok.
Let SHADOW_ok' : 0 <= shadow_off A <= 2 ^ 47 := SHADOW_ok.
Let RES_hullH : RES_hull_def SEGS A := RES_hull.

Let reg_sound' := APS.reg_sound SEGS A nx0 LIMIT SINV argH FS0.
Let reg_lit_sound' := APS.reg_lit_sound SEGS A nx0 LIMIT SINV argH FS0.
Let kentry_keep_sem' := APS.kentry_keep_sem SEGS.
Let kentry_apart_b_sem' := APS.kentry_apart_b_sem SEGS.
Let regs_ok_set_n' := APS.regs_ok_set_n.
Let in_ivs_map_den' := APS.in_ivs_map_den.
Let kimg_clip_in_hull' := APS.kimg_clip_in_hull A.
Let cs_ok_agree' := APS.cs_ok_agree SEGS A nx0 LIMIT SINV argH argH_agree SINV_agree FS0.
Let cs_ok_frame' := APS.cs_ok_frame SEGS A nx0 LIMIT SINV argH SINV_frame FS0.
Let hid_agree' := APS.hid_agree A nx0 argH argH_agree.
Let vis_add_sound' := APS.vis_add_sound SEGS A nx0 LIMIT HS XN XE XB SHADOW_ok SINV argH FS0 0%nat.
Let A_wf_allowA' := APS.A_wf_allowA A HS XN XE XB 0%nat.
Let know_ok_unhide' := APS.know_ok_unhide SEGS A.
Let hid_hull' := APS.hid_hull A HULL_ok argH argH_high.
Let H_off_segments_cs' := APS.H_off_segments_cs SEGS A SEGS_in_hull HULL_ok argH argH_high.
Let maps_match_exact' := APS.maps_match_exact nx0 HS XN XE XB.

Lemma mmap_len_sound : forall E cs R FULL model ne nlo nhi,
  CSOK E cs R FULL model -> mmap_len cs = Some (ne, nlo, nhi) ->
  let len := bv_unsigned (edenot E (reg cs 11)) in
  getr R (Z_to_bv 5 11) = Z_to_bv 64 len
  /\ 0 < len < 2 ^ 64
  /\ edenot E ne = Z_to_bv 64 (page_round_up_Z len)
  /\ 0 < nlo /\ nlo <= page_round_up_Z len <= nhi
  /\ page_round_up_Z len mod 4096 = 0
  /\ (forall E', edenot E' (reg cs 11) = edenot E (reg cs 11) -> edenot E' ne = edenot E ne).
Proof.
  intros E cs R FULL model ne nlo nhi HC HML len.
  pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ _ HC) as HK.
  pose proof (reg_sound' E cs R FULL model 11 HC ltac:(lia)) as R11. change (Z.of_nat 11) with 11 in R11.
  pose proof (u64_range (edenot E (reg cs 11))) as Hr.
  rewrite mmap_len_eq in HML.   unfold mmap_len_ref in HML.
  destruct (reg_lit cs 11) as [lz|] eqn:H11.
  - destruct (Z.ltb_spec 0 lz); [|discriminate]. injection HML as <- <- <-.
    destruct (reg_lit_sound' E cs R FULL model 11 lz HC ltac:(lia) H11) as [R11' Hlz]. change (Z.of_nat 11) with 11 in R11'.
    assert (Hlen : len = lz).
    { unfold len. rewrite <- R11, R11'. apply u64_lit. unfold two64 in Hlz. lia. }
    rewrite Hlen. pose proof (page_round_up_Z_bounds lz ltac:(lia)) as PB. unfold page_size in PB.
    rewrite page_up_eq.
    split; [exact R11'|]. split; [unfold two64 in Hlz; lia|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
    split; [apply page_round_up_Z_aligned'|]. intros E' _. reflexivity.
  - destruct (xlo (kn cs) (reg cs 11)) as [lo|] eqn:Hxl; [|discriminate].
    destruct (xhi (kn cs) (reg cs 11)) as [hi|] eqn:Hxh; [|discriminate].
    match type of HML with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
    injection HML as <- <- <-.
    apply andb_prop in Hc as [Hc Hhi]. apply andb_prop in Hc as [Hlo Hal].
    apply Z.ltb_lt in Hlo. apply Z.leb_le in Hal. apply Z.leb_le in Hhi.
    pose proof (xlo_sound SEGS E _ (kn cs) _ lo HK Hxl) as B1.
    pose proof (xhi_sound SEGS E _ (kn cs) _ hi HK Hxh) as B2.
    destruct (ealign_sound SEGS E _ (kn cs) (reg cs 11) HK) as [_ Hdiv].
    assert (Hmod : len mod 4096 = 0).
    { unfold len. destruct Hdiv as [q Hq]. rewrite Hq.
      replace (2 ^ ealign (kn cs) (reg cs 11)) with (2 ^ (ealign (kn cs) (reg cs 11) - 12) * 4096)
        by (rewrite <- (Z.pow_add_r 2 _ 12) by lia; f_equal; lia).
      rewrite Z.mul_assoc. apply Z.mod_mul. lia. }
    assert (Hpr : page_round_up_Z len = len).
    { unfold page_round_up_Z, page_size.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). unfold len in *. lia.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
    rewrite Hpr.
    split; [rewrite R11; symmetry; apply Z_to_bv_bv_unsigned|].
    split; [unfold len in *; lia|]. split; [symmetry; apply Z_to_bv_bv_unsigned|].
    split; [lia|]. split; [unfold len in *; lia|]. split; [exact Hmod|].
    intros E' HE'. exact HE'.
Qed.

Lemma bv5_of_nat : forall n, (n < 32)%nat -> Z_to_bv 5 (Z.of_nat n) = Z_to_bv 5 (Z.of_nat n).
Proof. reflexivity. Qed.
Lemma bv5_10 : (10%bv : bv 5) = Z_to_bv 5 (Z.of_nat 10).
Proof. apply bv_eq. reflexivity. Qed.
Lemma bv5_11 : (11%bv : bv 5) = Z_to_bv 5 (Z.of_nat 11).
Proof. apply bv_eq. reflexivity. Qed.
Lemma bv5_12 : (12%bv : bv 5) = Z_to_bv 5 (Z.of_nat 12).
Proof. apply bv_eq. reflexivity. Qed.
Lemma bv5_13 : (13%bv : bv 5) = Z_to_bv 5 (Z.of_nat 13).
Proof. apply bv_eq. reflexivity. Qed.
Lemma bv5_14 : (14%bv : bv 5) = Z_to_bv 5 (Z.of_nat 14).
Proof. apply bv_eq. reflexivity. Qed.
Lemma bv5_15 : (15%bv : bv 5) = Z_to_bv 5 (Z.of_nat 15).
Proof. apply bv_eq. reflexivity. Qed.
Lemma bv5_17 : (17%bv : bv 5) = Z_to_bv 5 (Z.of_nat 17).
Proof. apply bv_eq. reflexivity. Qed.

Lemma some_inj : forall {T} (a b : T), Some a = Some b -> a = b.
Proof. intros T a b H. injection H as H1. exact H1. Qed.

Lemma CEIL_eq : alloc_ceiling = CEIL.
Proof. reflexivity. Qed.
Lemma KHI_eq : kHighMemBeg = KHI.
Proof. reflexivity. Qed.
Lemma FLOOR_eq : bottomup_floor = FLOOR.
Proof. rewrite bottomup_floor_val. reflexivity. Qed.

Lemma Z_to_bv64_m1 : forall m1, m1 = two64 - 1 -> Z_to_bv 64 m1 = Z_to_bv 64 (-1).
Proof. intros m1 ->. apply bv_eq. rewrite !Z_to_bv_unsigned. reflexivity. Qed.

(* the reserved list is the image's own
   reservations plus the launch's (the vDSO pair, co_res' rx), which start at or above a_ylo cs. *)
Lemma reserved_free_above : forall E cs R FULL model (lo n : word),
  CSOK E cs R FULL model ->
  img_hi A <= bv_unsigned lo ->
  bv_unsigned lo + bv_unsigned n <= a_ylo cs ->
  region_free (vm_reserved (m_vmmaps model)) lo n = true.
Proof.
  intros E cs R FULL model lo n HC Hlo Hhi.
  destruct (co_res _ _ _ _ _ _ _ _ _ _ _ _ HC) as (rx & Hres & _ & _ & _ & Hrxy).
  rewrite Hres, region_free_app. apply andb_true_intro. split.
  - apply RefNodes.region_free_intro. intros b s Hin.
    pose proof (proj1 (Forall_forall _ _) RES_hullH _ Hin) as [H1 H2]. cbn [fst snd] in H1, H2. right. lia.
  - apply RefNodes.region_free_intro. intros b s Hin.
    pose proof (proj1 (Forall_forall _ _) Hrxy _ Hin) as H1. cbn [fst] in H1. left. lia.
Qed.

Lemma reserved_free_apart : forall E cs R FULL model (lo n : word),
  CSOK E cs R FULL model ->
  bv_unsigned lo + bv_unsigned n <= img_lo A \/ img_hi A <= bv_unsigned lo ->
  bv_unsigned lo + bv_unsigned n <= a_ylo cs ->
  region_free (vm_reserved (m_vmmaps model)) lo n = true.
Proof.
  intros E cs R FULL model lo n HC Hlo Hhi.
  destruct (co_res _ _ _ _ _ _ _ _ _ _ _ _ HC) as (rx & Hres & _ & _ & _ & Hrxy).
  rewrite Hres, region_free_app. apply andb_true_intro. split.
  - apply RefNodes.region_free_intro. intros b s Hin.
    pose proof (proj1 (Forall_forall _ _) RES_hullH _ Hin) as [H1 H2]. cbn [fst snd] in H1, H2.
    destruct Hlo as [Hlo|Hlo]; [left | right]; lia.
  - apply RefNodes.region_free_intro. intros b s Hin.
    pose proof (proj1 (Forall_forall _ _) Hrxy _ Hin) as H1. cbn [fst] in H1. left. lia.
Qed.

(* a region inside an existing map misses
   every reserved range, by co_mres. *)
Lemma reserved_free_inside : forall E cs R FULL model (iv : word * word) (lo n : word),
  CSOK E cs R FULL model ->
  In iv (vm_maps (m_vmmaps model)) ->
  bv_unsigned (fst iv) <= bv_unsigned lo ->
  bv_unsigned lo + bv_unsigned n <= bv_unsigned (fst iv) + bv_unsigned (snd iv) ->
  region_free (vm_reserved (m_vmmaps model)) lo n = true.
Proof.
  intros E cs R FULL model iv lo n HC Hin H1 H2.
  pose proof (proj1 (Forall_forall _ _) (co_mres _ _ _ _ _ _ _ _ _ _ _ _ HC) iv Hin) as HD.
  apply RefNodes.region_free_intro. intros b s Hb.
  pose proof (proj1 (Forall_forall _ _) HD (b, s) Hb) as D.
  unfold iv_disjoint in D. cbn [fst snd] in D. destruct D as [D|D]; [left|right]; lia.
Qed.

Lemma vis_add_inv : forall cs b n k cs2,
  vis_add A LIMIT cs b n k = Some cs2 ->
  exists nhi, xhi (kn cs) n = Some nhi /\
  cs2 = ACS (mk_ss (pc cs) (s_regs (a_ss cs)) (shadow_facts A (kn cs) (a_maps cs) b n ++ k) (nxt cs))
            (a_maps cs) (a_totsz cs) (a_ylo cs) (a_eager cs)
            ((b, n) :: a_vis cs) (a_ghost cs) (a_abytes cs + vis_cost nhi) (a_brk cs) (a_fd cs) (a_tidset cs).
Proof.
  intros cs b n k cs2 Hv. rewrite vis_add_eq in Hv.   unfold vis_add_ref in Hv.
  destruct (split_lit b) as [bb bk]. destruct (shadow_of A (kn cs) b n) as [[sb sk] sn] eqn:Hsh.
  destruct (xhi (kn cs) n) as [nhi|]; [|discriminate].
  match type of Hv with (if ?c then _ else _) = _ => destruct c; [|discriminate] end.
  injection Hv as <-. exists nhi. split; [reflexivity|]. unfold shadow_facts. rewrite Hsh. reflexivity.
Qed.

Lemma in_allow_ext : forall E cs cs', a_vis cs' = a_vis cs -> in_allow A E cs' = in_allow A E cs.
Proof. intros E cs cs' H. apply functional_extensionality. intros z. unfold in_allow, in_vis, in_sh. rewrite H. reflexivity. Qed.

Definition kind_none (k : mkind) : bool := match k with KNONE | KNONELAZY => true | _ => false end.
Definition kind_lazy (k : mkind) : bool := match k with KRWLAZY | KNONELAZY => true | _ => false end.

Record grant_post (kd : mkind) (a n : word) (model model' : Model) : Prop := GP {
  gp_maps : vm_maps (m_vmmaps model') = (a, n) :: vm_maps (m_vmmaps model);
  gp_res : vm_reserved (m_vmmaps model') = vm_reserved (m_vmmaps model);
  gp_noacc : vm_noaccess (m_vmmaps model') = (if kind_none kd then (a, n) :: vm_noaccess (m_vmmaps model) else vm_noaccess (m_vmmaps model));
  gp_lazy : m_vm_lazy model' = (if kind_lazy kd then (a, n) :: m_vm_lazy model else m_vm_lazy model);
  gp_mat : m_vm_materialized model' = m_vm_materialized model;
  gp_limit : vm_limit (m_vmmaps model') = vm_limit (m_vmmaps model);
  gp_brk : vm_brk (m_vmmaps model') = vm_brk (m_vmmaps model);
  gp_sbrk : vm_start_brk (m_vmmaps model') = vm_start_brk (m_vmmaps model);
  gp_mbase : vm_mmap_base (m_vmmaps model') = vm_mmap_base (m_vmmaps model);
  gp_halted : m_halted model' = m_halted model;
  gp_fds : m_fds model' = m_fds model;
  gp_fs : m_fs model' = m_fs model;
  gp_tid : m_tid model' = m_tid model;
  gp_isp : vm_init_sp (m_vmmaps model') = vm_init_sp (m_vmmaps model);
  (* for cs_ok's co_vdso and co_rdr *)
  gp_kernel : m_kernel model' = m_kernel model;
  gp_rdr : m_channel_reader model' = m_channel_reader model }.

(* the vDSO window moves only with the mmap
   base and the initial sp. *)
Lemma vdso_top_eq : forall h h',
  vm_mmap_base h' = vm_mmap_base h -> vm_init_sp h' = vm_init_sp h ->
  vdso_top h' = vdso_top h.
Proof. intros h h' E1 E2. unfold vdso_top, mmap_top, alloc_top. rewrite E1, E2. reflexivity. Qed.

Definition grant_mem (kd : mkind) (a n : word) (FULL FULL' : word -> option byte) : Prop :=
  (forall x : word, bv_unsigned x < bv_unsigned a \/ bv_unsigned a + bv_unsigned n <= bv_unsigned x -> FULL' x = FULL x)
  /\ (forall x : word, bv_unsigned a <= bv_unsigned x < bv_unsigned a + bv_unsigned n ->
        FULL' x = if kind_none kd then None else Some (Z_to_bv 8 0)).

Lemma vis_grant_out : forall kd (a n : word) model model' E cs cs1 (x : word),
  grant_post kd a n model model' ->
  a_vis cs1 = a_vis cs ->
  0 < bv_unsigned n -> bv_unsigned a mod 4096 = 0 -> bv_unsigned n mod 4096 = 0 ->
  (bv_unsigned x < bv_unsigned a \/ bv_unsigned a + bv_unsigned n <= bv_unsigned x) ->
  VIS E cs1 model' x = VIS E cs model x.
Proof.
  intros kd a n model model' E cs cs1 x GPo Hvis Hn Hal Hnl Hx.
  unfold vis. rewrite (gp_maps _ _ _ _ _ GPo), (gp_noacc _ _ _ _ _ GPo), (gp_lazy _ _ _ _ _ GPo).
  rewrite (alloc_top_isp _ _ (gp_isp _ _ _ _ _ GPo)).
  rewrite (in_allow_ext E cs cs1 Hvis).
  rewrite in_ivs_cons. cbn [fst snd].
  assert (T : ((bv_unsigned a <=? bv_unsigned x) && (bv_unsigned x <? bv_unsigned a + bv_unsigned n))%bool = false).
  { apply andb_false_iff. destruct Hx; [left; apply Z.leb_gt | right; apply Z.ltb_ge]; lia. }
  rewrite T. cbn [orb].
  assert (P : page_in_ranges (page_base x) ((a, n) :: m_vm_lazy model) = page_in_ranges (page_base x) (m_vm_lazy model)).
  { apply page_in_ranges_cons_out; [|exact Hn].
    pose proof (page_of_byte_out_aligned x (bv_unsigned a) (bv_unsigned a + bv_unsigned n) Hal ltac:(rewrite Z.add_mod, Hal, Hnl by lia; reflexivity) Hx).
    unfold page_size. lia. }
  destruct (kind_none kd); destruct (kind_lazy kd); rewrite ?in_ivs_cons; cbn [fst snd]; rewrite ?T, ?P; cbn [orb]; reflexivity.
Qed.

Lemma grant_wf : forall kd a n model model',
  grant_post kd a n model model' -> model_ivs_wf model ->
  bv_unsigned a + bv_unsigned n <= 2 ^ 64 -> model_ivs_wf model'.
Proof.
  intros kd a n model model' GPo (W1 & W2 & W3 & Wsp) Hb. unfold model_ivs_wf.
  rewrite (gp_maps _ _ _ _ _ GPo), (gp_noacc _ _ _ _ _ GPo), (gp_lazy _ _ _ _ _ GPo).
  assert (iv_wf (a, n)) by (unfold iv_wf, B, S; cbn; lia).
  split; [apply ivs_wf_cons; assumption|].
  split; [destruct (kind_none kd); try apply ivs_wf_cons; assumption|].
  split; [destruct (kind_lazy kd); try apply ivs_wf_cons; assumption|].
  unfold init_sp_ok in *. rewrite (gp_isp _ _ _ _ _ GPo). exact Wsp.
Qed.

Lemma grant_eager_le : forall kd a n model model',
  grant_post kd a n model model' -> model_ivs_wf model -> bv_unsigned a + bv_unsigned n <= 2 ^ 64 ->
  eager_used model' <= eager_used model + (if (kind_none kd || kind_lazy kd)%bool then 0 else bv_unsigned n).
Proof.
  intros kd a n model model' GPo Hwf Hb.
  pose proof (grant_wf kd a n model model' GPo Hwf Hb) as Hwf'.
  rewrite (eager_used_sem model' Hwf'), (eager_used_sem model Hwf).
  rewrite (gp_maps _ _ _ _ _ GPo).
  set (C := vm_noaccess (m_vmmaps model) ++ m_vm_lazy model).
  set (C' := vm_noaccess (m_vmmaps model') ++ m_vm_lazy model').
  cbn [sum_count].
  assert (MONO : sum_count (fun x => negb (covered C' x)) (vm_maps (m_vmmaps model))
                 <= sum_count (fun x => negb (covered C x)) (vm_maps (m_vmmaps model))).
  { apply sum_count_negb_covered_mono. intros x Hx. subst C C'.
    rewrite (gp_noacc _ _ _ _ _ GPo), (gp_lazy _ _ _ _ _ GPo). rewrite covered_app in Hx. rewrite covered_app.
    apply orb_true_iff in Hx. apply orb_true_iff.
    destruct Hx as [Hx|Hx]; [left|right]; [destruct (kind_none kd) | destruct (kind_lazy kd)]; try exact Hx;
      unfold covered in *; cbn [existsb]; rewrite Hx; apply orb_true_r. }
  assert (HEAD : iv_count (fun x => negb (covered C' x)) (a, n) <= (if (kind_none kd || kind_lazy kd)%bool then 0 else bv_unsigned n)).
  { destruct (kind_none kd || kind_lazy kd)%bool eqn:Hk.
    - unfold iv_count, B, S. cbn [fst snd]. rewrite zcount_false; [lia|]. intros x Hx.
      pose proof (u64_range n). rewrite Z2Nat.id in Hx by lia. apply negb_false_iff.
      subst C'. rewrite (gp_noacc _ _ _ _ _ GPo), (gp_lazy _ _ _ _ _ GPo). rewrite covered_app.
      assert (IN : in_iv (a, n) x = true).
      { unfold in_iv, in_rng, B, S. cbn [fst snd]. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
      apply orb_prop in Hk as [Hk|Hk]; rewrite Hk; unfold covered; cbn [existsb]; rewrite IN; cbn [orb];
        [reflexivity | apply orb_true_r].
    - unfold iv_count, S. cbn [snd]. pose proof (u64_range n).
      pose proof (zcount_le_len (fun x => negb (covered C' x)) (B (a, n)) (Z.to_nat (bv_unsigned n))). lia. }
  lia.
Qed.

Definition maps_apart (E : env) (ms : list amap) (lo n : Z) : Prop :=
  forall m, In m ms -> is_fog m = false ->
    lo + n <= bv_unsigned (edenot E (am_base m)) \/
    bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m)) <= lo.

Lemma maps_apart_of_region_free : forall E ms model (a n : word),
  maps_match E ms (vm_maps (m_vmmaps model)) ->
  region_free (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) a n = true ->
  maps_apart E ms (bv_unsigned a) (bv_unsigned n).
Proof.
  intros E ms model a n Hmaps Hrf m Hin Hnf.
  rewrite region_free_app in Hrf. apply andb_prop in Hrf as [_ Hrf].
  exact (RefNodes.region_free_In _ a n (edenot E (am_base m)) (edenot E (am_len m)) Hrf (maps_match_In E ms _ m Hmaps Hin Hnf)).
Qed.

Lemma inside_maps_apart : forall E M k ms b o l lo n,
  know_ok SEGS E M k -> maps_apart E ms lo n ->
  inside_maps k ms b o l = true ->
  estart E (SA b o) + elenZ E l <= lo \/ lo + n <= estart E (SA b o).
Proof.
  intros E M k ms b o l lo n HK Hap. induction ms as [|m ms IH]; intros H; [discriminate|].
  cbn [inside_maps] in H. apply orb_prop in H as [H|H].
  - apply andb_prop in H as [Hnf H]. apply negb_true_iff in Hnf.
    pose proof (APS.xinside_sh_sound SEGS E M k b o l (am_base m) 0 (am_len m) HK H) as [I1 I2].
    unfold estart in I1, I2 |- *. cbn [a_base a_off] in *. unfold elenZ in *.
    destruct (Hap m (or_introl eq_refl) Hnf); lia.
  - apply IH; [|exact H]. intros m' Hm'. apply Hap. right. exact Hm'.
Qed.

Lemma safe_range_apart : forall E M k ms b o l lo n,
  know_ok SEGS E M k -> maps_apart E ms lo n -> 0 < n ->
  (lo + n <= img_lo A \/ img_hi A <= lo) -> lo + n <= uE E e_band ->
  safe_range A k ms b o l = true ->
  estart E (SA b o) + elenZ E l <= lo \/ lo + n <= estart E (SA b o).
Proof.
  intros E M k ms b o l lo n HK Hap Hn Hlo Hhi H. unfold safe_range in H.
  apply orb_prop in H as [H|H]; [apply orb_prop in H as [H|H]; [apply orb_prop in H as [H|H]|]|].
  - destruct (xhi k l) as [lh|] eqn:Hlh; [|discriminate]. destruct (base_range k b) as [[blo bhi]|] eqn:Hb; [|discriminate].
    pose proof (xhi_sound SEGS E M k l lh HK Hlh) as L1. pose proof (base_range_sound SEGS E M k b blo bhi HK Hb) as [B1 B2].
    unfold estart, elenZ. cbn [a_base a_off].
    apply andb_prop in H as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2; lia.
  - pose proof (xinside_sound SEGS E M k b o l e_band 0 (ELit BANDLEN) HK H) as [I1 I2].
    unfold estart in I1 |- *. cbn [a_base a_off] in I1 |- *. unfold uE in Hhi. lia.
  - eapply inside_maps_apart; eassumption.
  -
    apply andb_prop in H as [H Hsw].
    pose proof (xinside_sound SEGS E M k b o l (ELit 0) SW_LO (ELit (KHI - SW_LO)) HK H) as [I1 I2].
    unfold estart in I1, I2 |- *. cbn [a_base a_off edenot] in I1, I2 |- *. rewrite u_lit64 in I1, I2.
    rewrite (APS.elenZ_lit E (KHI - SW_LO)) in I2 by (unfold KHI, SW_LO; lia). unfold two64 in *.
    change (0 mod 2 ^ 64) with 0 in I1, I2.
    assert (X : lo + n <= SW_LO \/ KHI <= lo).
    { unfold sw_tracked, sw_amaps in Hsw. cbn [forallb fst snd] in Hsw.
      assert (G : forall bb ll, existsb (is_lit_map bb ll) ms = true -> 0 <= bb < 2 ^ 64 -> 0 <= ll < 2 ^ 64 -> bb + ll <= lo \/ lo + n <= bb).
      { intros bb ll Hx Hb Hl. apply existsb_exists in Hx as (m & Hin & Hm). unfold is_lit_map in Hm.
        apply andb_prop in Hm as [Hm H3]. apply andb_prop in Hm as [H1 H2]. apply negb_true_iff in H1.
        apply expr_eqb_eq in H2. apply expr_eqb_eq in H3. destruct (Hap m Hin H1) as [X|X]; rewrite ?H2, ?H3 in X; cbn [edenot] in X;
        rewrite !u_lit64 in X; unfold two64 in X; rewrite !Z.mod_small in X by lia; [right|left]; lia. }
      apply andb_prop in Hsw as [H2 Hsw]. apply andb_prop in Hsw as [H3 Hsw]. apply andb_prop in Hsw as [H4 _].
      pose proof (G _ _ H2) as X2. pose proof (G _ _ H3) as X3. pose proof (G _ _ H4) as X4. unfold SW_LO, KHI in *.
      specialize (X2 ltac:(lia) ltac:(lia)). specialize (X3 ltac:(lia) ltac:(lia)). specialize (X4 ltac:(lia) ltac:(lia)). lia. }
    unfold SW_LO, KHI in *. lia.
Qed.

Lemma grant_keep_apart : forall E M k ms K lo n,
  know_ok SEGS E M k -> maps_apart E ms lo n -> 0 < n -> (lo + n <= img_lo A \/ img_hi A <= lo) -> lo + n <= uE E e_band ->
  grant_keep_b A k ms K = true ->
  match K with KImg _ _ => False | _ => True end ->
  kfoot_apart E K lo n.
Proof.
  intros E M k ms K lo n HK Hap Hn Hlo Hhi H HnI. unfold kfoot_apart, kfoot.
  destruct K as [[b o] w v|[b o] l|[b o] l kb|ilo ihi|e m|e rlo rhi|[b o] l|a1 n1 a2 n2|[b o] l fc|[b o] l]; cbn [grant_keep_b] in H;
    try exact I; [apply andb_prop in H as [Hw H]; apply Nat.leb_le in Hw| | | destruct HnI | | |];
    pose proof (safe_range_apart E M k ms b o _ lo n HK Hap Hn Hlo Hhi H) as D; try lia.
  rewrite elenZ_lit'' in D by lia. lia.
Qed.

Lemma kn_grant_filter_ok : forall E M M' k ms lo n,
  know_ok SEGS E M k -> maps_apart E ms lo n -> 0 < n -> (lo + n <= img_lo A \/ img_hi A <= lo) -> lo + n <= uE E e_band ->
  (forall x : word, bv_unsigned x < lo \/ lo + n <= bv_unsigned x -> M' x = M x) ->
  know_ok SEGS E M' (kn_grant_filter A k ms).
Proof.
  intros E M M' k ms lo n HK Hap Hn Hlo Hhi Hout. unfold kn_grant_filter.
  pose proof (kimg_clip_in_hull' (List.filter (grant_keep_b A k ms) k)) as Hhull.
  unfold know_ok. apply Forall_forall. intros K Hin.
  pose proof (proj1 (Forall_forall _ _) Hhull K Hin) as HKh.
  apply kimg_clip_incl in Hin. apply filter_In in Hin as [Hin Hkeep].
  pose proof (proj1 (Forall_forall _ _) HK K Hin) as HKK.
  eapply kentry_keep_sem'; [exact HKK | | exact Hout].
  destruct K as [| | |ilo ihi| | | | | |];
    try (eapply grant_keep_apart; [exact HK | exact Hap | exact Hn | exact Hlo | exact Hhi | exact Hkeep | exact I]).

  unfold kfoot_apart, kfoot. cbn in HKh. lia.
Qed.

Lemma regs_ok_regupd_same : forall E sr R n (v : word),
  regs_ok E sr R -> (0 < n < 32)%nat -> getr R (Z_to_bv 5 (Z.of_nat n)) = v ->
  regs_ok E sr (regupd R (Z_to_bv 5 (Z.of_nat n)) v).
Proof.
  intros E sr R n v HR Hn Hv r.
  assert (Hne : Z_to_bv 5 (Z.of_nat n) <> 0%bv).
  { intros Hz. apply (f_equal bv_unsigned) in Hz. rewrite Z_to_bv_unsigned in Hz. unfold bv_wrap in Hz.
    change (bv_modulus 5) with 32%Z in Hz. rewrite Z.mod_small in Hz by lia.
    replace (bv_unsigned (0%bv : bv 5)) with 0%Z in Hz by reflexivity. lia. }
  destruct (bv_eqb r (Z_to_bv 5 (Z.of_nat n))) eqn:Hr.
  - apply (proj1 (bv_eqb_eq _ _)) in Hr. subst r. rewrite getr_same by exact Hne. rewrite <- Hv. apply HR.
  - assert (Hr' : r <> Z_to_bv 5 (Z.of_nat n)) by (intros ->; rewrite bv_eqb_refl in Hr; discriminate).
    rewrite getr_other by exact Hr'. apply HR.
Qed.

Lemma grant_new_facts : forall E cs R FULL model (a n : word) nZ,
  CSOK E cs R FULL model ->
  region_free (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) a n = true ->
  bv_unsigned n = nZ -> 0 < nZ -> (bv_unsigned a + nZ <= img_lo A \/ img_hi A <= bv_unsigned a) ->
  bv_unsigned a + nZ <= alloc_top (m_vmmaps model) ->
  forall x : word, bv_unsigned a <= bv_unsigned x < bv_unsigned a + nZ ->
    in_ivs (bv_unsigned x) (vm_maps (m_vmmaps model)) = false
    /\ in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model)) = false
    /\ argH E x = false /\ in_hull A (bv_unsigned x) = false /\ (alloc_top (m_vmmaps model) <=? bv_unsigned x) = false
    /\ VIS E cs model x = false.
Proof.
  intros E cs R FULL model a n nZ HC Hrf Un HnZ Himg HaC x Hx.
  rewrite region_free_app in Hrf. apply andb_prop in Hrf as [_ Hrf2].
  pose proof (region_free_sem _ a n (bv_unsigned x) Hrf2 ltac:(rewrite Un; lia) ltac:(rewrite Un; lia)) as M0.
  assert (N0 : in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model)) = false).
  { destruct (in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model))) eqn:En; [|reflexivity]. exfalso.
    apply (co_nasub _ _ _ _ _ _ _ _ _ _ _ _ HC) in En. congruence. }
  assert (Hh : in_hull A (bv_unsigned x) = false).
  { unfold in_hull. apply andb_false_iff. destruct Himg; [left; apply Z.leb_gt | right; apply Z.ltb_ge]; lia. }
  assert (Hc : (alloc_top (m_vmmaps model) <=? bv_unsigned x) = false) by (apply Z.leb_gt; lia).
  repeat split; try assumption.
  - destruct (argH E x) eqn:Ea; [|reflexivity]. pose proof (co_argh _ _ _ _ _ _ _ _ _ _ _ _ HC x Ea). lia.
  - unfold vis. rewrite Hh, Hc, M0. reflexivity.
Qed.

Lemma lazy_in_maps_cons : forall model model' (a n : word) (b : bool),
  lazy_in_maps model ->
  vm_maps (m_vmmaps model') = (a, n) :: vm_maps (m_vmmaps model) ->
  m_vm_lazy model' = (if b then (a, n) :: m_vm_lazy model else m_vm_lazy model) ->
  lazy_in_maps model'.
Proof.
  intros model model' a n b HL Hm Hz iv Hin Hpos. rewrite Hm. rewrite Hz in Hin.
  destruct b.
  - destruct Hin as [<- | Hin].
    + exists (a, n). split; [left; reflexivity | cbn [fst snd]; lia].
    + destruct (HL iv Hin Hpos) as (e & He & E1 & E2). exists e. split; [right; exact He | lia].
  - destruct (HL iv Hin Hpos) as (e & He & E1 & E2). exists e. split; [right; exact He | lia].
Qed.

Lemma grant_cs1_ok : forall E cs R FULL model kd (a n : word) nZ model' FULL' sr' R' knew be ne nhi (eager : bool) ylo' nx',
  CSOK E cs R FULL model ->
  bv_unsigned n = nZ -> 0 < nZ -> nZ mod 4096 = 0 -> bv_unsigned a mod 4096 = 0 ->
  0 < bv_unsigned a -> (bv_unsigned a + nZ <= img_lo A \/ img_hi A <= bv_unsigned a) ->
  (kind_lazy kd = true -> img_hi A <= bv_unsigned a) ->
  bv_unsigned a + nZ <= alloc_top (m_vmmaps model) ->
  region_free (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) a n = true ->
  grant_post kd a n model model' -> grant_mem kd a n FULL FULL' ->
  regs_ok E sr' R' ->
  edenot E be = a -> edenot E ne = n ->
  know_ok SEGS E (MR E cs model' FULL') knew ->
  (kind_none kd || kind_lazy kd = negb eager)%bool -> is_tok_kind kd = false -> nZ <= nhi ->
  (eager = true -> a_eager cs + a_abytes cs + nhi <= LIMIT) ->
  (forall Y, a_ylo cs <= Y -> Y mod 4096 = 0 -> Y <= bv_unsigned (vm_mmap_base (m_vmmaps model)) ->
      ledger_split (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) kHighMemBeg Y ->
      exists Y', ylo' <= Y' /\ Y' mod 4096 = 0 /\ Y' <= bv_unsigned (vm_mmap_base (m_vmmaps model)) /\
        ledger_split (vm_reserved (m_vmmaps model) ++ (a, n) :: vm_maps (m_vmmaps model)) kHighMemBeg Y') ->
  ylo' <= a_ylo cs ->
  (forall m, In m (a_maps cs) -> is_hole m = true ->
     bv_unsigned a + nZ <= uE E (am_base m) \/ uE E (am_base m) + uE E (am_len m) <= bv_unsigned a) ->
  let cs1 := add_entry cs sr' (knew ++ kn_grant_filter A (kn cs) (a_maps cs)) nx' (AM be ne kd) nhi eager ylo' in
  CSOK E cs1 R' FULL' model'
  /\ (forall x : word, bv_unsigned x < bv_unsigned a \/ bv_unsigned a + nZ <= bv_unsigned x ->
        MR E cs1 model' FULL' x = MR E cs model FULL x)
  /\ MR E cs1 model' FULL' = MR E cs model' FULL'.
Proof.
  intros E cs R FULL model kd a n nZ model' FULL' sr' R' knew be ne nhi eager ylo' nx'
         HC Un HnZpos HnZal Hal Hapos Himg_a Hlzimg HaC Hrf GPo [GM1 GM2] Hregs Hbase HneE Hknew Hkind Hkfog Hnhi Hbudget Hsplit Hylo Hholes cs1.
  pose proof (u64_range a) as Ra. pose proof (alloc_top_cs _ _ _ _ _ _ _ _ _ _ _ _ HC) as HaC'. unfold CEIL, ATOPMAX in HaC'.
  pose proof (band_alloc_top _ _ _ _ _ _ _ _ _ _ _ _ HC) as Hband.
  pose proof (alloc_top_isp _ _ (gp_isp _ _ _ _ _ GPo)) as Hatop.
  pose proof HULL_ok' as (HU0 & HU1 & HU2 & HU3).
  pose proof (co_maps _ _ _ _ _ _ _ _ _ _ _ _ HC) as Hmaps.
  pose proof (maps_apart_of_region_free E (a_maps cs) model a n Hmaps Hrf) as Hapart. rewrite Un in Hapart.
  pose proof (co_wf _ _ _ _ _ _ _ _ _ _ _ _ HC) as Hwf.
  pose proof (grant_new_facts E cs R FULL model a n nZ HC Hrf Un HnZpos Himg_a HaC) as NEW.

  assert (VISOUT : forall x : word, bv_unsigned x < bv_unsigned a \/ bv_unsigned a + nZ <= bv_unsigned x ->
                    VIS E cs1 model' x = VIS E cs model x).
  { intros x Hx. eapply vis_grant_out; [exact GPo | reflexivity | rewrite Un; lia | exact Hal | rewrite Un; exact HnZal | rewrite Un; exact Hx]. }
  assert (HIDOUT : forall x : word, bv_unsigned x < bv_unsigned a \/ bv_unsigned a + nZ <= bv_unsigned x ->
                    HID E cs1 model' x = HID E cs model x).
  { intros x Hx. unfold hid. rewrite (VISOUT x Hx). reflexivity. }
  assert (MROUT : forall x : word, bv_unsigned x < bv_unsigned a \/ bv_unsigned a + nZ <= bv_unsigned x ->
                   MR E cs1 model' FULL' x = MR E cs model FULL x).
  { intros x Hx. unfold Mr, mrestrict. rewrite (HIDOUT x Hx). rewrite (GM1 x) by (rewrite Un; exact Hx). reflexivity. }
  assert (MRSAME : MR E cs1 model' FULL' = MR E cs model' FULL').
  { unfold Mr. rewrite (hid_ext A argH E cs cs1 model') by reflexivity. reflexivity. }
  split; [| split; [exact MROUT | exact MRSAME]].

  pose proof (grant_wf kd a n model model' GPo Hwf ltac:(rewrite Un; lia)) as Hwf'.
  destruct HC as [Xregs Xlog Xknow Xhalt Xfds Xfs Xtid Xres Xlimit Xmaps Xholes Xseps Xwf Xbounds Xlazyb Xnasub Xnone Xkinds Xtotsz Xsplit Xbrk Xsbrk Xeager Xabytes Xminv Xzero Xsinv Xisp Xargh Xlazyin Xnaal Xmres Xvdso Xrdr].
  constructor.
  all: unfold cs1, add_entry; cbn [a_ss a_maps a_totsz a_ylo a_eager a_vis a_ghost a_abytes a_brk a_fd a_tidset kn s_regs s_log s_know s_next mk_ss].
  all: try change (ALLOW E (ACS ?s ?m ?t ?y ?e (a_vis cs) (a_ghost cs) ?ab ?br ?fd ?ti)) with (ALLOW E cs).
  -   exact Hregs.
  -   reflexivity.
  -   apply Forall_app. split.
    + unfold cs1, add_entry in MRSAME. cbn [kn a_ss s_know mk_ss] in MRSAME. rewrite MRSAME. exact Hknew.
    + eapply kn_grant_filter_ok; [exact Xknow | exact Hapart | lia | exact Himg_a | rewrite Hband; exact HaC | exact MROUT].
  -   rewrite (gp_halted _ _ _ _ _ GPo). exact Xhalt.
  -   unfold fds_ok in *. rewrite (gp_fds _ _ _ _ _ GPo), (gp_fs _ _ _ _ _ GPo). exact Xfds.
  -   rewrite (gp_fs _ _ _ _ _ GPo). exact Xfs.
  -   rewrite (gp_tid _ _ _ _ _ GPo). exact Xtid.
  -   rewrite (gp_res _ _ _ _ _ GPo). eapply co_res_ylo_mono; [exact Hylo | exact Xres].
  -   rewrite (gp_limit _ _ _ _ _ GPo). exact Xlimit.
  -   rewrite (gp_maps _ _ _ _ _ GPo). rewrite <- Hbase, <- HneE. apply maps_match_cons; [exact Hkfog | exact Xmaps].
  -
    rewrite (gp_res _ _ _ _ _ GPo), (gp_maps _ _ _ _ _ GPo). apply Forall_cons.
    + intros Hh. exfalso. unfold is_hole in Hh. cbn [am_kind] in Hh. destruct kd; cbn in Hkfog, Hh; discriminate.
    + apply Forall_forall. intros m Hm Hk. destruct (proj1 (Forall_forall _ _) Xholes m Hm Hk) as [F1 F2]. split; [|lia].
      intros iv Hiv. apply in_app_iff in Hiv as [Hiv|[<-|Hiv]].
      * apply F1. apply in_app_iff. left. exact Hiv.
      * cbn [fst snd]. rewrite Un. pose proof (Hholes m Hm Hk). lia.
      * apply F1. apply in_app_iff. right. exact Hiv.
  -   rewrite (gp_maps _ _ _ _ _ GPo). constructor; [|exact Xseps].
    apply Forall_forall. intros [b s] Hin. unfold iv_disjoint. cbn [fst snd]. rewrite Un.
    rewrite region_free_app in Hrf. apply andb_prop in Hrf as [_ Hrf2].
    pose proof (RefNodes.region_free_In _ a n b s Hrf2 Hin). rewrite Un in *. lia.
  -   exact Hwf'.
  -   rewrite (gp_maps _ _ _ _ _ GPo), Hatop. apply Forall_cons; [|exact Xbounds]. cbn [fst snd]. rewrite Un. repeat split; lia.
  -   rewrite (gp_lazy _ _ _ _ _ GPo), Hatop. destruct (kind_lazy kd) eqn:Klz; [apply Forall_cons; [cbn [fst snd]; rewrite Un; specialize (Hlzimg eq_refl); lia|]|]; exact Xlazyb.
  -   intros z Hz. rewrite (gp_maps _ _ _ _ _ GPo). rewrite in_ivs_cons. rewrite (gp_noacc _ _ _ _ _ GPo) in Hz.
    destruct (kind_none kd); [rewrite in_ivs_cons in Hz; apply orb_prop in Hz as [Hz|Hz]; [rewrite Hz; reflexivity|]|];
      rewrite (Xnasub z Hz); apply orb_true_r.
  -   apply Forall_cons.
    + cbn [am_kind amap_den am_base am_len]. intros Hk. rewrite (gp_noacc _ _ _ _ _ GPo).
      replace (kind_none kd) with true by (destruct Hk as [-> | ->]; reflexivity). left. unfold amap_den. cbn [am_base am_len]. rewrite Hbase, HneE. reflexivity.
    + apply Forall_forall. intros m Hm Hk. rewrite (gp_noacc _ _ _ _ _ GPo).
      pose proof (proj1 (Forall_forall _ _) Xnone m Hm Hk) as X. destruct (kind_none kd); [right|]; exact X.
  -   apply Forall_cons.
    + cbn [am_kind am_base am_len]. intros Hk x Hx. subst kd. rewrite Hbase, HneE, Un in Hx. cbn in Hkind.
      rewrite (gp_noacc _ _ _ _ _ GPo), (gp_lazy _ _ _ _ _ GPo). cbn [kind_none kind_lazy]. split.
      * exact (proj1 (proj2 (NEW x Hx))).
      * destruct (page_of_byte_in_aligned x (bv_unsigned a) (bv_unsigned a + nZ) Hal ltac:(rewrite Z.add_mod, Hal, HnZal by lia; reflexivity) Hx) as [P1 P2].
        apply page_in_ranges_cons_in; unfold page_size; rewrite ?Un; lia.
    + apply Forall_forall. intros m Hm Hk x Hx.
      destruct (proj1 (Forall_forall _ _) Xkinds m Hm Hk x Hx) as [K1 K2].
      rewrite (gp_noacc _ _ _ _ _ GPo), (gp_lazy _ _ _ _ _ GPo). split.
      * destruct (kind_none kd); [|exact K1]. rewrite in_ivs_cons. cbn [fst snd]. rewrite K1, Un.
        pose proof (Hapart m Hm ltac:(unfold is_fog; rewrite Hk; reflexivity)) as D.
        replace ((bv_unsigned a <=? bv_unsigned x) && (bv_unsigned x <? bv_unsigned a + nZ))%bool with false; [reflexivity|].
        symmetry. apply andb_false_iff. destruct D; [right; apply Z.ltb_ge | left; apply Z.leb_gt]; lia.
      * destruct (kind_lazy kd); [|exact K2]. rewrite page_in_ranges_cons, K2. apply orb_true_r.
  -   rewrite (gp_res _ _ _ _ _ GPo), (gp_maps _ _ _ _ _ GPo).
    rewrite sum_sizes_app in *. cbn [sum_sizes snd]. rewrite Un. cbn [sum_sizes] in Xtotsz. lia.
  -   rewrite (gp_res _ _ _ _ _ GPo), (gp_maps _ _ _ _ _ GPo), (gp_mbase _ _ _ _ _ GPo).
    destruct Xsplit as (Y & HY1 & HY2 & HY3 & HY4). exact (Hsplit Y HY1 HY2 HY3 HY4).
  -   rewrite (gp_brk _ _ _ _ _ GPo). exact Xbrk.
  -   rewrite (gp_brk _ _ _ _ _ GPo), (gp_sbrk _ _ _ _ _ GPo). exact Xsbrk.
  -   pose proof (grant_eager_le kd a n model model' GPo Xwf ltac:(rewrite Un; lia)) as EG. rewrite Hkind in EG.
    destruct eager; cbn [negb] in EG; [|lia]. rewrite Un in EG. lia.
  -   exact Xabytes.
  -   destruct Xminv as [N1 N2 N3 N4 N5]. constructor; rewrite ?(gp_mat _ _ _ _ _ GPo), ?(gp_limit _ _ _ _ _ GPo); try assumption.
    + intros p Hp. rewrite (gp_lazy _ _ _ _ _ GPo). destruct (kind_lazy kd); [rewrite page_in_ranges_cons, (N4 p Hp); apply orb_true_r | exact (N4 p Hp)].
    + pose proof (grant_eager_le kd a n model model' GPo Xwf ltac:(rewrite Un; lia)) as EG. rewrite Hkind in EG.
      destruct eager; cbn [negb] in EG; [|lia]. rewrite Un in EG. specialize (Hbudget eq_refl). lia.
  -   intros x Hh Hm Hna Hlz Hgh.
    destruct (Z_lt_le_dec (bv_unsigned x) (bv_unsigned a)) as [Hlt|Hge]; [|destruct (Z_lt_le_dec (bv_unsigned x) (bv_unsigned a + nZ)) as [Hlt2|Hge2]].
    + rewrite (GM1 x) by lia. apply Xzero; [rewrite <- (HIDOUT x) by lia; exact Hh | | | | exact Hgh].
      * rewrite (gp_maps _ _ _ _ _ GPo), in_ivs_cons in Hm. apply orb_prop in Hm as [Hm|Hm]; [|exact Hm].
        apply andb_prop in Hm as [Hm _]. apply Z.leb_le in Hm. cbn [fst] in Hm. lia.
      * rewrite (gp_noacc _ _ _ _ _ GPo) in Hna. destruct (kind_none kd); [rewrite in_ivs_cons in Hna; apply orb_false_iff in Hna as [_ Hna]|]; exact Hna.
      * rewrite (gp_lazy _ _ _ _ _ GPo) in Hlz. destruct (kind_lazy kd); [|exact Hlz].
        rewrite page_in_ranges_cons_out in Hlz; [exact Hlz | | rewrite Un; lia].
        pose proof (page_of_byte_out_aligned x (bv_unsigned a) (bv_unsigned a + nZ) Hal ltac:(rewrite Z.add_mod, Hal, HnZal by lia; reflexivity) ltac:(lia)). unfold page_size. rewrite Un. lia.
    +   rewrite (GM2 x) by (rewrite Un; lia).
      rewrite (gp_noacc _ _ _ _ _ GPo) in Hna. destruct (kind_none kd); [|reflexivity].
      rewrite in_ivs_cons in Hna. cbn [fst snd] in Hna. apply orb_false_iff in Hna as [Hna _].
      apply andb_false_iff in Hna as [Hna|Hna]; [apply Z.leb_gt in Hna | apply Z.ltb_ge in Hna; rewrite Un in Hna]; lia.
    + rewrite (GM1 x) by (rewrite Un; lia). apply Xzero; [rewrite <- (HIDOUT x) by lia; exact Hh | | | | exact Hgh].
      * rewrite (gp_maps _ _ _ _ _ GPo), in_ivs_cons in Hm. apply orb_prop in Hm as [Hm|Hm]; [|exact Hm].
        apply andb_prop in Hm as [_ Hm]. apply Z.ltb_lt in Hm. cbn [fst snd] in Hm. rewrite Un in Hm. lia.
      * rewrite (gp_noacc _ _ _ _ _ GPo) in Hna. destruct (kind_none kd); [rewrite in_ivs_cons in Hna; apply orb_false_iff in Hna as [_ Hna]|]; exact Hna.
      * rewrite (gp_lazy _ _ _ _ _ GPo) in Hlz. destruct (kind_lazy kd); [|exact Hlz].
        rewrite page_in_ranges_cons_out in Hlz; [exact Hlz | | rewrite Un; lia].
        pose proof (page_of_byte_out_aligned x (bv_unsigned a) (bv_unsigned a + nZ) Hal ltac:(rewrite Z.add_mod, Hal, HnZal by lia; reflexivity) ltac:(lia)). unfold page_size. rewrite Un. lia.
  -   eapply SINV_frame; [|exact Xsinv]. intros x Hx. apply GM1. pose proof (Xargh _ Hx). rewrite Un. lia.
  -   rewrite (gp_isp _ _ _ _ _ GPo). exact Xisp.
  -   rewrite Hatop. exact Xargh.
  -   exact (lazy_in_maps_cons model model' a n (kind_lazy kd) Xlazyin (gp_maps _ _ _ _ _ GPo) (gp_lazy _ _ _ _ _ GPo)).
  -   rewrite (gp_noacc _ _ _ _ _ GPo). destruct (kind_none kd); [apply Forall_cons; [cbn [fst snd]; rewrite Un; split; [assumption| split; [assumption| lia]]|]|]; exact Xnaal.
  - (* the new map is clear of every reserved range *)
    rewrite (gp_res _ _ _ _ _ GPo), (gp_maps _ _ _ _ _ GPo). apply Forall_cons; [|exact Xmres].
    rewrite region_free_app in Hrf. apply andb_prop in Hrf as [Hrf1 _].
    apply Forall_forall. intros [b s] Hin. unfold iv_disjoint. cbn [fst snd]. rewrite Un.
    pose proof (RefNodes.region_free_In _ a n b s Hrf1 Hin). rewrite Un in *. lia.
  - (* co_vdso (the same): the vDSO pair and the reserved list are unchanged by the grant *)
    rewrite (gp_res _ _ _ _ _ GPo), (gp_kernel _ _ _ _ _ GPo),
      (vdso_top_eq _ _ (gp_mbase _ _ _ _ _ GPo) (gp_isp _ _ _ _ _ GPo)).
    exact Xvdso.
  - (* co_rdr (the same): the grant keeps the channel reader *)
    rewrite (gp_rdr _ _ _ _ _ GPo). exact Xrdr.
Qed.

Lemma null_kend_pure : forall base ne nlo,
  Forall (fun K => match K with KImg _ _ => False | _ => True end) (null_kend base ne nlo).
Proof. intros. unfold null_kend. destruct ne; repeat constructor. Qed.

Lemma escale_4096_denot : forall E v (a : word),
  ev E v = Z_to_bv 64 (bv_unsigned a / 4096) -> bv_unsigned a mod 4096 = 0 ->
  edenot E (escale 4096 (EVar v)) = a.
Proof.
  intros E v a Hv Hal. unfold escale. rewrite mkMd_denot. cbn [edenot]. rewrite Hv.
  pose proof (u64_range a) as Ra. apply bv_eq. rewrite u_mul64.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
  rewrite !u64_lit by lia. rewrite Z.mod_small; lia.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma kmem_ok : forall E M b ne (lo n : Z),
  estart E (SA b 0) = lo -> elenZ E ne = n -> 0 <= lo < 2 ^ 64 -> 0 <= n -> lo + n <= 2 ^ 64 ->
  (forall x : word, lo <= bv_unsigned x < lo + n -> M x = Some (Z_to_bv 8 0)) ->
  know_ok SEGS E M [KWr (SA b 0) ne; KZero (SA b 0) ne].
Proof.
  intros E M b ne lo n Hs Hn Hlo Hn0 Hhi BYTE.
  assert (Hfl : flat E (SA b 0) (elenZ E ne)) by (unfold flat; rewrite Hs, Hn; lia).
  constructor; [|constructor; [|constructor]]; cbn [kentry_ok]; split; try exact Hfl; rewrite ?Hs, ?Hn.
  - intros d w Hd Hdw. destruct w as [|w']; [reflexivity|].
    apply store_ok_of_all; [rewrite u64_lit by lia; lia|].
    intros x Hx. rewrite u64_lit in Hx by lia. unfold wview. rewrite (BYTE x) by lia. discriminate.
  - intros i Hi. apply BYTE. rewrite u64_lit by lia. lia.
Qed.

Lemma kimg_in_hull_pure : forall k,
  Forall (fun K => match K with KImg _ _ => False | _ => True end) k -> kimg_in_hull A k.
Proof.
  intros k H. unfold kimg_in_hull. apply Forall_forall. intros K Hin.
  pose proof (proj1 (Forall_forall _ _) H K Hin) as HK. destruct K; try exact I. destruct HK.
Qed.

Lemma kdisj_new_pure : forall ms nb ne,
  Forall (fun K => match K with KImg _ _ => False | _ => True end) (kdisj_new ms nb ne).
Proof.
  intros ms nb ne. unfold kdisj_new. apply Forall_flat_map. apply Forall_forall. intros m _.
  destruct (is_fog m); [apply Forall_nil|].
  destruct (am_base m); (apply Forall_cons; [exact I | apply Forall_nil]) || apply Forall_nil.
Qed.

Lemma grant_vis_add : forall E cs1 cs2 base ne R FULL model (a n : word) nZ,
  CSOK E cs1 R FULL model ->
  vis_add A LIMIT cs1 base ne ([KWr (SA base 0) ne; KZero (SA base 0) ne] ++ kn cs1) = Some cs2 ->
  kimg_in_hull A (kn cs1) ->
  edenot E base = a -> edenot E ne = n -> bv_unsigned n = nZ -> 0 <= nZ -> bv_unsigned a + nZ <= 2 ^ 64 ->
  (forall x : word, bv_unsigned a <= bv_unsigned x < bv_unsigned a + nZ ->
     in_ivs (bv_unsigned x) (vm_maps (m_vmmaps model)) = true
     /\ in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model)) = false
     /\ argH E x = false) ->
  (forall x : word, bv_unsigned a <= bv_unsigned x < bv_unsigned a + nZ -> FULL x = Some (Z_to_bv 8 0)) ->
  CSOK E cs2 R FULL model.
Proof.
  intros E cs1 cs2 base ne R FULL model a n nZ HC1 Hva Hkh Hbase Hne Un HnZ Hhi NEW ZERO.
  pose proof (u64_range a) as Ra.
  eapply vis_add_sound'; [exact Hva | exact HC1 |].
  destruct (vis_add_inv cs1 base ne _ cs2 Hva) as (nhi & Hnhi & Ecs2).
  apply Forall_app. split.
  -
    eapply (kmem_ok E _ base ne (bv_unsigned a) nZ); [unfold estart; cbn [a_base a_off]; rewrite Hbase; lia | unfold elenZ; rewrite Hne; exact Un | lia | lia | lia |].
    intros x Hx. destruct (NEW x Hx) as (N1 & N2 & N3).
    unfold Mr, mrestrict, hid. rewrite N3. cbn [orb].
    unfold vis. rewrite N1, N2. cbn [negb andb].
    assert (Hal : in_allow A E cs2 (bv_unsigned x) = true).
    { unfold in_allow, in_vis. rewrite Ecs2. cbn [a_vis existsb fst snd]. unfold uE. rewrite Hbase, Hne, Un.
      rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity. }
    rewrite Hal. rewrite !orb_true_r. cbn [negb]. apply ZERO. exact Hx.
  -
    pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ _ HC1) as HK1. unfold Mr in HK1 |- *.
    eapply know_ok_unhide'; [apply H_off_segments_cs' | exact Hkh | | | exact HK1].
    + intros y Hy. rewrite Ecs2 in Hy. eapply hid_cons_sub. exact Hy.
    + intros y Hy. apply hid_hull'. exact Hy.
Qed.

Lemma grant_vis_add_k : forall E cs1 cs2 base ne R FULL model (a n : word) nZ k0,
  CSOK E cs1 R FULL model ->
  vis_add A LIMIT cs1 base ne ([KWr (SA base 0) ne; KZero (SA base 0) ne] ++ k0) = Some cs2 ->
  know_ok SEGS E (MR E cs1 model FULL) k0 -> kimg_in_hull A k0 ->
  edenot E base = a -> edenot E ne = n -> bv_unsigned n = nZ -> 0 <= nZ -> bv_unsigned a + nZ <= 2 ^ 64 ->
  (forall x : word, bv_unsigned a <= bv_unsigned x < bv_unsigned a + nZ ->
     in_ivs (bv_unsigned x) (vm_maps (m_vmmaps model)) = true
     /\ in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model)) = false
     /\ argH E x = false) ->
  (forall x : word, bv_unsigned a <= bv_unsigned x < bv_unsigned a + nZ -> FULL x = Some (Z_to_bv 8 0)) ->
  CSOK E cs2 R FULL model.
Proof.
  intros E cs1 cs2 base ne R FULL model a n nZ k0 HC1 Hva HK0 Hkh Hbase Hne Un HnZ Hhi NEW ZERO.
  pose proof (u64_range a) as Ra.
  eapply vis_add_sound'; [exact Hva | exact HC1 |].
  destruct (vis_add_inv cs1 base ne _ cs2 Hva) as (nhi & Hnhi & Ecs2).
  apply Forall_app. split.
  - eapply (kmem_ok E _ base ne (bv_unsigned a) nZ); [unfold estart; cbn [a_base a_off]; rewrite Hbase; lia | unfold elenZ; rewrite Hne; exact Un | lia | lia | lia |].
    intros x Hx. destruct (NEW x Hx) as (N1 & N2 & N3).
    unfold Mr, mrestrict, hid. rewrite N3. cbn [orb].
    unfold vis. rewrite N1, N2. cbn [negb andb].
    assert (Hal : in_allow A E cs2 (bv_unsigned x) = true).
    { unfold in_allow, in_vis. rewrite Ecs2. cbn [a_vis existsb fst snd]. unfold uE. rewrite Hbase, Hne, Un.
      rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity. }
    rewrite Hal. rewrite !orb_true_r. cbn [negb]. apply ZERO. exact Hx.
  - unfold Mr in HK0 |- *.
    eapply know_ok_unhide'; [apply H_off_segments_cs' | exact Hkh | | | exact HK0].
    + intros y Hy. rewrite Ecs2 in Hy. eapply hid_cons_sub. exact Hy.
    + intros y Hy. apply hid_hull'. exact Hy.
Qed.

Lemma null_kend2_ok : forall E M base ne nlo (a n : word),
  edenot E base = a -> edenot E ne = n ->
  4096 <= bv_unsigned a -> nlo <= bv_unsigned n -> bv_unsigned a + bv_unsigned n <= ATOPMAX ->
  know_ok SEGS E M (null_kend2 base ne nlo).
Proof.
  intros E M base ne nlo a n Hb Hn Hlo Hnlo HaC. unfold null_kend2.
  pose proof (u64_range a) as Ra. pose proof (u64_range n) as Rn. unfold two64 in *.
  destruct ne; try (apply Forall_nil); apply Forall_cons; try apply Forall_nil;
    cbn [kentry_ok]; unfold eadd; rewrite AX2S.mkAlu_denot; cbn [alu64 alu]; rewrite bv_add_unsigned, Hb, Hn;
    unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64)%Z;
    unfold ATOPMAX in *; rewrite Z.mod_small by lia; lia.
Qed.

Lemma null2_kfacts_pure : forall cs ne nlo,
  Forall (fun K => match K with KImg _ _ => False | _ => True end) (null2_kfacts A cs ne nlo).
Proof.
  intros cs ne nlo. unfold null2_kfacts, null2_kw, null_kend2.
  apply Forall_app; split; [destruct (null2_lowok cs nlo); destruct (null2_highok nlo); repeat constructor|].
  apply Forall_cons; [exact I|]. apply Forall_app; split; [destruct ne; repeat constructor|].
  apply Forall_app; split; [apply kdisj_new_pure|].
  repeat constructor.
Qed.

Lemma KHI_mod : KHI mod 4096 = 0.
Proof. reflexivity. Qed.

Lemma mmap_null2_cs1 : forall cs kd (eager : bool) ne nlo nhi E R FULL model (a : word) model' FULL',
  CSOK E cs R FULL model ->
  mmap_len cs = Some (ne, nlo, nhi) ->
  null2_ok A nx0 LIMIT cs eager ne nlo nhi = true ->
  (kind_lazy kd = true -> img_lo A - 4096 < nlo) ->
  (kind_none kd || kind_lazy kd = negb eager)%bool -> is_tok_kind kd = false ->
  let len := bv_unsigned (edenot E (reg cs 11)) in
  let nZ := page_round_up_Z len in
  let n := Z_to_bv 64 nZ in
  pin_guard model a nZ = true ->
  grant_post kd a n model model' -> grant_mem kd a n FULL FULL' ->
  let v := nxt cs in
  let E' := ext1 E v (Z_to_bv 64 (bv_unsigned a / 4096)) in
  CSOK E' (null2_cs1 A cs kd eager ne nhi nlo) (regupd R (Z_to_bv 5 (Z.of_nat 10)) a) FULL' model'
  /\ edenot E' (escale 4096 (EVar v)) = a /\ edenot E' ne = n /\ bv_unsigned n = nZ
  /\ env_agree nx0 E E'
  /\ (forall x : word, bv_unsigned a <= bv_unsigned x < bv_unsigned a + nZ ->
        in_ivs (bv_unsigned x) (vm_maps (m_vmmaps model')) = true
        /\ in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model)) = false
        /\ argH E' x = false)
  /\ (bv_unsigned a + nZ <= null2_loc cs -> forall M, kentry_ok SEGS E' M (null2_wl cs ne nlo))
  /\ (KHI <= bv_unsigned a -> forall M, kentry_ok SEGS E' M (null2_wh cs nlo))
  /\ (bv_unsigned a + nZ <= null2_loc cs \/ KHI <= bv_unsigned a)
  /\ bv_unsigned a + nZ <= alloc_top (m_vmmaps model).
Proof.
  intros cs kd eager ne nlo nhi E R FULL model a model' FULL' HC HML Hok Hlzn Hkind Hkfog len nZ n Hg GPo GM v E'.
  unfold null2_ok in Hok.
  apply andb_prop in Hok as [Hok Hnoh]. apply andb_prop in Hok as [Hok Hylo]. apply andb_prop in Hok as [Hok Hnlo0].
  apply andb_prop in Hok as [Hok Himgloc]. apply andb_prop in Hok as [Hok Hloc]. apply andb_prop in Hok as [Hok Hbud].
  apply andb_prop in Hok as [Hok Hgap]. apply andb_prop in Hok as [Hfresh Hnev].
  apply Z.leb_le in Hylo. apply Z.leb_le in Hnlo0. apply Z.leb_le in Himgloc. apply Z.ltb_lt in Hloc.
  assert (Hnoholes : Forall (fun m => is_hole m = false) (a_maps cs)).
  { unfold no_holes in Hnoh. apply Forall_forall. intros m Hm. pose proof (proj1 (forallb_forall _ _) Hnoh m Hm) as X. apply negb_true_iff in X. exact X. }

  destruct (mmap_len_sound E cs R FULL model ne nlo nhi HC HML) as (R11 & Hlen & Hne & Hnlo & HnZ & HnZal & HneE).
  fold len in R11, Hlen, Hne, HnZ, HnZal. fold nZ in Hne, HnZ, HnZal.
  pose proof (page_round_up_Z_bounds len ltac:(lia)) as PB. fold nZ in PB. unfold page_size in PB.
  unfold pin_guard in Hg. apply andb_prop in Hg as [Hg Hrf]. apply andb_prop in Hg as [Hg Hceil].
  apply andb_prop in Hg as [Hal Hpos].
  apply Z.eqb_eq in Hal. apply Z.ltb_lt in Hpos. apply Z.leb_le in Hceil. fold n in Hrf. unfold page_size in Hal.
  pose proof (alloc_top_cs _ _ _ _ _ _ _ _ _ _ _ _ HC) as HAT. unfold CEIL, ATOPMAX in HAT.
  pose proof (u64_range a) as Ra.
  assert (Un : bv_unsigned n = nZ) by (subst n; apply u64_lit; lia).
  pose proof HULL_ok' as (HU0 & HU1 & HU2 & HU3). pose proof HULL_cover as [HLT HCOV].
  assert (Ha4096 : 4096 <= bv_unsigned a).
  { destruct (Z_lt_le_dec (bv_unsigned a) 4096) as [Hlt|Hge]; [|exact Hge]. exfalso. rewrite Z.mod_small in Hal by lia. lia. }
  pose proof (cover_down_le (a_maps cs) KHI (length (a_maps cs))) as CL. fold (null2_loc cs) in CL.
  pose proof (cover_down_nonneg (a_maps cs) KHI (length (a_maps cs)) ltac:(unfold KHI; lia)) as CN. fold (null2_loc cs) in CN.

  pose proof (ext1_agree'' E v (Z_to_bv 64 (bv_unsigned a / 4096))) as Hag. fold E' in Hag.
  destruct (fresh_ok_parts nx0 cs Hfresh) as (Fsr & Fkn & Fmaps & Fvis & Fbrk & Ffd & Fle). fold v in Fsr, Fkn, Fmaps, Fvis, Fbrk, Ffd, Fle.
  assert (HC' : CSOK E' cs R FULL model) by (eapply cs_ok_agree'; [exact Hag | exact Hfresh | exact HC]).
  assert (Hag0 : env_agree nx0 E E') by (eapply env_agree_le'; [exact Hag | exact Fle]).
  assert (Hv : ev E' v = Z_to_bv 64 (bv_unsigned a / 4096)) by apply ext1_at.
  assert (Hbase : edenot E' (escale 4096 (EVar v)) = a) by (apply escale_4096_denot; assumption).
  assert (HneE' : edenot E' ne = n).
  { rewrite (HneE E'); [exact Hne|]. symmetry. eapply edenot_agree'; [exact Hag|]. unfold reg. apply nth_sr_vars_lt'; [exact Fsr | lia]. }
  assert (HnZpos : 0 < nZ) by lia.
  pose proof (co_maps _ _ _ _ _ _ _ _ _ _ _ _ HC') as Hmaps.
  pose proof (maps_apart_of_region_free E' (a_maps cs) model a n Hmaps Hrf) as Hapart. rewrite Un in Hapart.

  assert (HW : bv_unsigned a + nZ <= null2_loc cs \/ KHI <= bv_unsigned a).
  { rewrite <- Un. apply (region_free_cover _ a n (null2_loc cs) KHI Hrf); [rewrite Un; lia | exact Hloc |].
    intros z Hz. unfold null2_loc in Hz.
    destruct (cover_down_sound E' (a_maps cs) (vm_maps (m_vmmaps model)) KHI (length (a_maps cs)) z Hmaps Hz) as (iv & Hin & Hiv).
    exists iv. split; [apply in_app_iff; right; exact Hin | exact Hiv]. }

  assert (HHULL : bv_unsigned a + nZ <= img_lo A \/ img_hi A <= bv_unsigned a).
  { rewrite <- Un. apply (region_free_cover _ a n (img_lo A) (img_hi A) Hrf); [rewrite Un; lia | exact HLT |].
    intros z Hz. destruct (HCOV z Hz) as (iv & Hin & Hiv). exists iv. split; [|exact Hiv].
    apply in_app_iff; left.
    destruct (co_res _ _ _ _ _ _ _ _ _ _ _ _ HC) as (rx & Hres & _). rewrite Hres.
    apply in_app_iff; left. exact Hin. }

  assert (HLZIMG : kind_lazy kd = true -> img_hi A <= bv_unsigned a).
  { intros Klz. specialize (Hlzn Klz). destruct HHULL as [HH|HH]; [lia | exact HH]. }
  pose proof (grant_new_facts E' cs R FULL model a n nZ HC' Hrf Un HnZpos HHULL Hceil) as NEW.
  pose proof (band_alloc_top _ _ _ _ _ _ _ _ _ _ _ _ HC') as HBAND.

  assert (WL : bv_unsigned a + nZ <= null2_loc cs -> forall M, kentry_ok SEGS E' M (null2_wl cs ne nlo)).
  { intros Hlow M. unfold null2_wl. fold v. cbn [kentry_ok edenot]. rewrite Hv.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    rewrite u64_lit by lia. lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
  assert (WH : KHI <= bv_unsigned a -> forall M, kentry_ok SEGS E' M (null2_wh cs nlo)).
  { intros Hhigh M. unfold null2_wh. fold v. cbn [kentry_ok edenot]. rewrite Hv.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    rewrite u64_lit by lia. unfold KHI, ATOPMAX in *. lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }

  destruct (grant_cs1_ok E' cs R FULL model kd a n nZ model' FULL'
              (sr_upd (s_regs (a_ss cs)) 10 (escale 4096 (EVar v))) (regupd R (Z_to_bv 5 (Z.of_nat 10)) a)
              (null2_kfacts A cs ne nlo) (escale 4096 (EVar v)) ne nhi eager (a_ylo cs) (Datatypes.S v)
              HC' Un HnZpos HnZal Hal Hpos HHULL HLZIMG Hceil Hrf GPo GM) as (HC1 & MROUT & MRSAME).
  - apply regs_ok_set_n'; [exact (co_regs _ _ _ _ _ _ _ _ _ _ _ _ HC') | lia | exact Hbase].
  - exact Hbase.
  - exact HneE'.
  -   unfold null2_kfacts. fold v.
    apply Forall_app; split; [|apply Forall_cons; [|apply Forall_app; split; [|apply Forall_app; split]]].
    +   unfold null2_kw, null2_lowok, null2_highok.
      destruct (Z.leb_spec (4096 + nlo) (null2_loc cs)) as [HL|HL]; destruct (Z.leb_spec (KHI + nlo) ATOPMAX) as [HH|HH];
        try apply Forall_nil; apply Forall_cons; try apply Forall_nil.
      *   apply WL. destruct HW as [HW|HW]; [exact HW|]. unfold ATOPMAX in HH. lia.
      *   apply WH. destruct HW as [HW|HW]; [lia | exact HW].
    +   cbn [kentry_ok edenot]. rewrite Hv.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
      rewrite u64_lit by lia. unfold ATOPMAX. lia.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
    + eapply null_kend2_ok; [exact Hbase | exact HneE' | exact Ha4096 | rewrite Un; lia | rewrite Un; unfold ATOPMAX; lia].
    +   unfold kdisj_new. apply Forall_flat_map. apply Forall_forall. intros m Hm.
      destruct (is_fog m) eqn:Hfm; [apply Forall_nil|].
      pose proof (Hapart m Hm Hfm) as D.
      assert (DJ : kentry_ok SEGS E' (MR E' cs model' FULL') (KDisj (SA (am_base m) 0) (am_len m) (SA (escale 4096 (EVar v)) 0) ne)).
      { cbn [kentry_ok]. unfold estart, elenZ. cbn [a_base a_off]. rewrite Hbase, HneE', Un. lia. }
      destruct (am_base m); try (apply Forall_cons; [exact DJ|apply Forall_nil]); apply Forall_nil.
    +
      apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]]]; cbn [kentry_ok]; unfold estart, elenZ; cbn [a_base a_off edenot].
      * rewrite Hbase, HneE', Un, !u_lit64. rewrite !Z.mod_small by (unfold two64, KHI in *; lia). lia.
      * rewrite Hbase, HneE', Un, !u_lit64. rewrite !Z.mod_small by (unfold two64, KHI in *; lia). lia.
      * rewrite Hbase, HneE', Un. unfold uE in HBAND. rewrite HBAND. lia.
  - exact Hkind.
  - exact Hkfog.
  - lia.
  - intros ->. cbn in Hbud. unfold budget_ok in Hbud. apply Z.leb_le in Hbud. exact Hbud.
  -   intros Y0 HY01 HY02 HY03 HY04. exists (Z.min Y0 KHI).
    split; [lia|]. split; [destruct (Z.min_spec Y0 KHI) as [[_ ->]|[_ ->]]; [exact HY02 | exact KHI_mod]|]. split; [lia|].
    apply ledger_split_app_inv in HY04 as [S1 S2]. apply ledger_split_app; [eapply ledger_split_mono; [exact S1 | lia]|].
    apply ledger_split_cons; [eapply ledger_split_mono; [exact S2 | lia]|]. rewrite Un, KHI_eq. destruct HW; [left | right]; lia.
  - lia.
  - intros m Hm Hk. exfalso. pose proof (proj1 (Forall_forall _ _) Hnoholes m Hm) as X. congruence.
  - split; [exact HC1|]. split; [exact Hbase|]. split; [exact HneE'|]. split; [exact Un|]. split; [exact Hag0|].
    split.
    { intros x Hx. destruct (NEW x Hx) as (N0 & N1 & N2 & N3 & N4 & _).
      split; [|auto]. rewrite (gp_maps _ _ _ _ _ GPo), in_ivs_cons. cbn [fst snd]. rewrite Un.
      apply orb_true_iff. left. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
    split; [exact WL|]. split; [exact WH|]. split; [exact HW | exact Hceil].
Qed.

Lemma gap_weight_eq : forall nZ l, gap_weight nZ l = sum_sizes l + Z.of_nat (length l) * (nZ + 4095).
Proof. induction l as [|[b sz] l IH]; cbn -[Z.of_nat Z.add Z.mul]; [lia|]. rewrite IH. rewrite Nat2Z.inj_succ. cbn [snd]. lia. Qed.

(* grant_ok_na now carries
   Placement.linux_place_is, so the free gap the plan's totals leave only shows that Linux's search cannot come back
   empty; Placement.linux_place_exists turns it into the address Linux itself gives. The two length premises are
   what that lemma asks for. The count now includes the launch's extra reservations (n_resx), as gap_ok does. *)
Lemma gap_ok_sound : forall E cs R FULL model nhi nZ,
  CSOK E cs R FULL model -> gap_ok A cs nhi = true ->
  0 < nZ <= nhi -> nZ mod page_size = 0 ->
  exists a : word, grant_ok_na (Z_to_bv 64 0) model a nZ = true.
Proof.
  intros E cs R FULL model nhi nZ HC Hg HnZ HnZal. unfold gap_ok in Hg. apply Z.leb_le in Hg.
  pose proof (co_totsz _ _ _ _ _ _ _ _ _ _ _ _ HC) as T.
  assert (L : (length (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) <= n_res A + n_resx A + length (a_maps cs))%nat).
  { destruct (co_res _ _ _ _ _ _ _ _ _ _ _ _ HC) as (rx & Hres & _ & Hcnt & _).
    rewrite length_app, Hres, length_app, RES_len'.
    pose proof (maps_match_length E _ _ (co_maps _ _ _ _ _ _ _ _ _ _ _ _ HC)). lia. }
  assert (GW : gw_sizes (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) <= a_totsz cs).
  { pose proof (gap_weight_sizes nZ (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model))) as G1.
    rewrite gap_weight_eq in G1. lia. }
  destruct (free_gap_of_totals (m_vmmaps model) nZ (a_totsz cs) ltac:(lia) GW) as (g & Hal & Hfl & Hc & Hfree).
  { rewrite FLOOR_eq, CEIL_eq.
    assert (0 <= a_totsz cs).
    { assert (0 <= sum_sizes (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model))); [|lia].
      clear. induction (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) as [|[b sz] l IH]; cbn; [lia|]. pose proof (u64_range sz). lia. }
    set (len1 := length (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model))) in *.
    set (len2 := (n_res A + n_resx A + length (a_maps cs))%nat) in *.
    assert (Z.of_nat len1 * (nZ + 4095) <= Z.of_nat len2 * (nhi + 4095)) by nia. nia. }
  pose proof bottomup_floor_val as Hfv. pose proof alloc_ceiling_val as Hcv.
  assert (HnZ0 : (0 < nZ)%Z) by lia.
  assert (Htop : (g + nZ <= alloc_top (m_vmmaps model))%Z).
  { pose proof (alloc_ceiling_le_alloc_top (m_vmmaps model)
                  (proj2 (proj2 (proj2 (co_wf _ _ _ _ _ _ _ _ _ _ _ _ HC))))) as X. lia. }
  destruct (Placement.linux_place_exists (m_vmmaps model) (kb_thp (m_kernel model))
              (Z_to_bv 64 0) nZ HnZ0 HnZal
              ltac:(exists g; right; repeat split;
                    [ exact Hal
                    | match goal with
                      | |- (?L <= _)%Z =>
                          assert (HL : L = 0x2aaaaab000%Z) by (vm_compute; reflexivity);
                          rewrite HL; lia
                      end
                    | exact Htop
                    | exact Hfree ])) as (a & Hpl).
  destruct (Placement.linux_place_admissible (m_vmmaps model) (kb_thp (m_kernel model))
              (Z_to_bv 64 0) nZ a HnZ0 HnZal Hpl) as (_ & Apos & Ahi & _).
  assert (ATL : alloc_top (m_vmmaps model) < 2 ^ 64) by (alloc_top_bounds; unfold two_pow_64 in *; lia).
  exists (Z_to_bv 64 a).
  apply (grant_ok_na_of_pin _ _ _ _ HnZ0 HnZal).
  unfold grant_ok_na_pin.
  apply (Placement.linux_place_is_iff _ _ _ _ _ HnZ0 HnZal).
  rewrite u64_lit by lia. exact Hpl.
Qed.

(* the kernel's answer for the NULL hint, Linux's own placement *)
Lemma gap_ok_sound_pin : forall E cs R FULL model nhi nZ,
  CSOK E cs R FULL model -> gap_ok A cs nhi = true ->
  0 < nZ <= nhi -> nZ mod page_size = 0 ->
  exists a : word, grant_ok_na_pin (Z_to_bv 64 0) model a nZ = true.
Proof.
  intros E cs R FULL model nhi nZ HC Hg HnZ HnZal.
  destruct (gap_ok_sound E cs R FULL model nhi nZ HC Hg HnZ HnZal) as [a Ha]. exists a.
  exact (grant_ok_na_pin_of_gate _ _ _ _ Ha).
Qed.

Lemma budget_slack : forall E cs R FULL model extra,
  CSOK E cs R FULL model -> budget_ok LIMIT cs extra = true ->
  vm_backing_used model + extra <= vm_limit (m_vmmaps model).
Proof.
  intros E cs R FULL model extra HC Hb. unfold budget_ok in Hb. apply Z.leb_le in Hb.
  pose proof (vm_backing_used_le (ALLOW E cs) model (co_minv _ _ _ _ _ _ _ _ _ _ _ _ HC) (A_wf_allowA' E cs)).
  pose proof (co_eager _ _ _ _ _ _ _ _ _ _ _ _ HC). pose proof (co_abytes _ _ _ _ _ _ _ _ _ _ _ _ HC).
  pose proof (co_limit _ _ _ _ _ _ _ _ _ _ _ _ HC). lia.
Qed.

Lemma lazy_interior_fresh : forall (a n : word),
  bv_unsigned a mod 4096 = 0 -> bv_unsigned n mod 4096 = 0 -> 0 < bv_unsigned n ->
  bv_unsigned a + bv_unsigned n <= 2 ^ 64 -> lazy_interior a n = [(a, n)].
Proof. intros. apply lazy_interior_aligned; unfold page_size; assumption. Qed.

Lemma refuse_eq : forall cs,
  refuse cs = with_ss cs (mk_ss (pc cs + 4) (sr_upd (s_regs (a_ss cs)) 10 (ELit ENOMEM_RET)) (kn cs) (nxt cs)).
Proof. reflexivity. Qed.

Lemma refuse_pc : forall cs, pc (refuse cs) = pc cs + 4.
Proof. reflexivity. Qed.

Lemma refuse_nxt : forall cs, nxt (refuse cs) = nxt cs.
Proof. reflexivity. Qed.

Lemma refuse_ok : forall E cs R FULL model,
  CSOK E cs R FULL model ->
  CSOK E (refuse cs) (regupd R (Z_to_bv 5 (Z.of_nat 10)) (errno_ret ENOMEM)) FULL model.
Proof.
  intros E cs R FULL model HC. rewrite refuse_eq.
  eapply cs_ok_frame'; [exact HC | apply same_but_materialized_refl | exact (co_minv _ _ _ _ _ _ _ _ _ _ _ _ HC) | | reflexivity | exact (co_know _ _ _ _ _ _ _ _ _ _ _ _ HC) | intros; reflexivity].
  cbn [s_regs mk_ss]. apply regs_ok_set_n'; [exact (co_regs _ _ _ _ _ _ _ _ _ _ _ _ HC) | lia |].
  cbn [edenot]. rewrite errno_ret_ENOMEM. reflexivity.
Qed.

Lemma refuse_cont : forall cs E R FULL model TA,
  CSOK E cs R FULL model -> 0 <= pc cs -> pc cs + 4 < 2 ^ 64 ->
  (forall E' R' FULL' model', env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> CSOK E' (refuse cs) R' FULL' model' -> m_fs model' = m_fs model ->
      srealizes (SEGS ++ VSEGS) (cfg R' (pc (refuse cs)) FULL' model') TA) ->
  srealizes (SEGS ++ VSEGS) (mkCfg (mkst (regupd R 10 (errno_ret ENOMEM)) (v_addi (Z_to_bv 64 (pc cs)) 4) FULL (seg_rom (SEGS ++ VSEGS))) model) TA.
Proof.
  intros cs E R FULL model TA HC Hp0 Hp4 HKA.
  specialize (HKA E (regupd R (Z_to_bv 5 (Z.of_nat 10)) (errno_ret ENOMEM)) FULL model
                  (conj (env_agree_refl' _ _) (env_agree_refl' _ _)) (refuse_ok E cs R FULL model HC) eq_refl).
  unfold cfg_of in HKA. rewrite refuse_pc, <- bv5_10 in HKA. rewrite (v_addi_pc (pc cs) Hp0 Hp4). exact HKA.
Qed.

Lemma page_aligned_sound : forall E M k e,
  know_ok SEGS E M k -> page_aligned k e = true -> bv_unsigned (edenot E e) mod 4096 = 0.
Proof.
  intros E M k e HK H.
  assert (GEN : 12 <= ealign k e -> bv_unsigned (edenot E e) mod 4096 = 0).
  { intros Hle. destruct (ealign_sound SEGS E M k e HK) as [Hr [q Hq]]. rewrite Hq.
    replace (2 ^ ealign k e) with (2 ^ (ealign k e - 12) * 4096) by (rewrite <- (Z.pow_add_r 2 _ 12) by lia; f_equal; lia).
    rewrite Z.mul_assoc. apply Z.mod_mul. lia. }
  unfold page_aligned in H. destruct e as [z| | | | | | |]; try (apply GEN; apply Z.leb_le; exact H).
  apply Z.eqb_eq in H. cbn [edenot]. rewrite Z_to_bv_unsigned, bv_wrap64_mod.
  rewrite Z.mod_mod_divide; [exact H | exists (2 ^ 52); reflexivity].
Qed.

Lemma fixed_args_sound : forall E cs R FULL model top b off ne nlo nhi,
  CSOK E cs R FULL model -> fixed_args A cs top = Some (b, off, ne, nlo, nhi) ->
  split_lit (reg cs 10) = (b, off) /\ mmap_len cs = Some (ne, nlo, nhi)
  /\ bv_unsigned (edenot E (reg cs 10)) mod 4096 = 0
  /\ 0 < bv_unsigned (edenot E (reg cs 10))
  /\ img_hi A <= bv_unsigned (edenot E (reg cs 10))
  /\ bv_unsigned (edenot E (reg cs 10)) + nhi <= top
  /\ getr R (Z_to_bv 5 (Z.of_nat 10)) = edenot E (reg cs 10)
  /\ flat_x (kn cs) b off ne = true.
Proof.
  intros E cs R FULL model top b off ne nlo nhi HC H. unfold fixed_args in H.
  pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ _ HC) as HK.
  destruct (split_lit (reg cs 10)) as [b0 off0] eqn:Hsp.
  destruct (mmap_len cs) as [[[ne0 nlo0] nhi0]|] eqn:HML; [|discriminate].
  destruct (xlo (kn cs) (reg cs 10)) as [alo|] eqn:Hxl; [|discriminate].
  destruct (xhi (kn cs) (reg cs 10)) as [ahi|] eqn:Hxh; [|discriminate].
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
  apply andb_prop in Hc as [Hc Hflat].
  injection H as <- <- <- <- <-.
  apply andb_prop in Hc as [Hc Htop]. apply andb_prop in Hc as [Hc Himg]. apply andb_prop in Hc as [Hpa Hpos].
  apply Z.ltb_lt in Hpos. apply Z.leb_le in Himg. apply Z.leb_le in Htop.
  pose proof (xlo_sound SEGS E _ (kn cs) _ alo HK Hxl). pose proof (xhi_sound SEGS E _ (kn cs) _ ahi HK Hxh).
  repeat split; try lia.
  - eapply page_aligned_sound; [exact HK | exact Hpa].
  - apply (reg_sound' E cs R FULL model); [exact HC | lia].
  - exact Hflat.
Qed.

Lemma fixed_args_in_sound : forall E cs R FULL model top b off ne nlo nhi,
  CSOK E cs R FULL model -> fixed_args_in cs top = Some (b, off, ne, nlo, nhi) ->
  split_lit (reg cs 10) = (b, off) /\ mmap_len cs = Some (ne, nlo, nhi)
  /\ bv_unsigned (edenot E (reg cs 10)) mod 4096 = 0
  /\ 0 < bv_unsigned (edenot E (reg cs 10))
  /\ bv_unsigned (edenot E (reg cs 10)) + nhi <= top
  /\ getr R (Z_to_bv 5 (Z.of_nat 10)) = edenot E (reg cs 10)
  /\ flat_x (kn cs) b off ne = true.
Proof.
  intros E cs R FULL model top b off ne nlo nhi HC H. unfold fixed_args_in in H.
  pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ _ HC) as HK.
  destruct (split_lit (reg cs 10)) as [b0 off0] eqn:Hsp.
  destruct (mmap_len cs) as [[[ne0 nlo0] nhi0]|] eqn:HML; [|discriminate].
  destruct (xlo (kn cs) (reg cs 10)) as [alo|] eqn:Hxl; [|discriminate].
  destruct (xhi (kn cs) (reg cs 10)) as [ahi|] eqn:Hxh; [|discriminate].
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
  apply andb_prop in Hc as [Hc Hflat].
  injection H as <- <- <- <- <-.
  apply andb_prop in Hc as [Hc Htop]. apply andb_prop in Hc as [Hpa Hpos].
  apply Z.ltb_lt in Hpos. apply Z.leb_le in Htop.
  pose proof (xlo_sound SEGS E _ (kn cs) _ alo HK Hxl). pose proof (xhi_sound SEGS E _ (kn cs) _ ahi HK Hxh).
  repeat split; try lia.
  - eapply page_aligned_sound; [exact HK | exact Hpa].
  - apply (reg_sound' E cs R FULL model); [exact HC | lia].
  - exact Hflat.
Qed.

Lemma split_flat_estart : forall E M k e b off n,
  know_ok SEGS E M k -> split_lit e = (b, off) -> flat_x k b off n = true ->
  estart E (SA b off) = bv_unsigned (edenot E e)
  /\ estart E (SA b off) + bv_unsigned (edenot E n) <= 2 ^ 64 /\ 0 < bv_unsigned (edenot E n).
Proof.
  intros E M k e b off n HK Hsp Hfl.
  destruct (APS.flat_x_sound SEGS E M k b off n HK Hfl) as (F1 & F2 & F3).
  pose proof (APS.u_of_split E e b off Hsp ltac:(lia)). repeat split; lia.
Qed.

Lemma region_free_of_apart : forall E cs R FULL model b off ne (lo n : word),
  CSOK E cs R FULL model -> no_fog (a_maps cs) = true ->
  forallb (fun m => ranges_apart_x (kn cs) b off ne (am_base m) 0 (am_len m)) (a_maps cs) = true ->
  estart E (SA b off) = bv_unsigned lo -> elenZ E ne = bv_unsigned n ->
  img_hi A <= bv_unsigned lo ->
  bv_unsigned lo + bv_unsigned n <= a_ylo cs ->
  region_free (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) lo n = true.
Proof.
  intros E cs R FULL model b off ne lo n HC Hnf Hall Hs Hn Himg Hylo.
  rewrite region_free_app. apply andb_true_intro. split.
  - eapply reserved_free_above; [exact HC | exact Himg | exact Hylo].
  - rewrite (proj1 (maps_match_exact' E _ _ Hnf) (co_maps _ _ _ _ _ _ _ _ _ _ _ _ HC)). apply RefNodes.region_free_intro. intros bm sm Hin.
    apply in_map_iff in Hin as (m & Hm & Hinm). unfold amap_den in Hm. injection Hm as <- <-.
    pose proof (proj1 (forallb_forall _ _) Hall m Hinm) as Hap.
    pose proof (ranges_apart_x_sound SEGS E _ (kn cs) b off ne (am_base m) 0 (am_len m) (co_know _ _ _ _ _ _ _ _ _ _ _ _ HC) Hap) as D.
    unfold estart in D at 2 3. cbn [a_base a_off] in D. unfold elenZ in D, Hn. rewrite Hs, Hn in D. lia.
Qed.

Definition fixed_cs1 (cs : acs) (kd : mkind) (eager : bool) (ne : expr) (nhi : Z) : acs :=
  let k := kn cs in
  let m := AM (reg cs 10) ne kd in
  let ksh := if mkind_eqb kd KRWLAZY then flat_map (fun p => shadow_facts A k [m] (fst p) (snd p)) (a_vis cs) else [] in
  add_entry cs (s_regs (a_ss cs)) (ksh ++ kn_grant_filter A k (a_maps cs)) (nxt cs) m nhi eager (a_ylo cs).

Lemma shadow_facts_new_ok : forall E cs R FULL model (a n : word) nZ ne model' FULL',
  CSOK E cs R FULL model ->
  bv_unsigned n = nZ -> edenot E ne = n -> bv_unsigned a + nZ <= CEIL -> edenot E (reg cs 10) = a ->
  grant_post KRWLAZY a n model model' -> grant_mem KRWLAZY a n FULL FULL' ->
  (forall x : word, bv_unsigned a <= bv_unsigned x < bv_unsigned a + nZ ->
     in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model)) = false /\ argH E x = false) ->
  know_ok SEGS E (MR E cs model' FULL')
    (flat_map (fun p => shadow_facts A (kn cs) [AM (reg cs 10) ne KRWLAZY] (fst p) (snd p)) (a_vis cs)).
Proof.
  intros E cs R FULL model a n nZ ne model' FULL' HC Un Hne HaC Hra GPo [GM1 GM2] NEW.
  pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ _ HC) as HK.
  pose proof (u64_range a) as Ra. pose proof SHADOW_ok' as SO.
  unfold know_ok. apply Forall_flat_map. apply Forall_forall. intros p Hp.
  unfold shadow_facts.
  destruct (shadow_of A (kn cs) (fst p) (snd p)) as [[sb sk] sn] eqn:Hsh.
  destruct (find_containing_sh (kn cs) [AM (reg cs 10) ne KRWLAZY] [KRWLAZY] sb sk sn) as [m|] eqn:Hf; [|constructor].
  unfold find_containing_sh in Hf. cbn [find] in Hf.
  match type of Hf with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
  apply andb_prop in Hc as [_ Hins]. cbn [am_base am_len] in Hins.
  pose proof (APS.xinside_sh_sound SEGS E _ (kn cs) sb sk sn (reg cs 10) 0 ne HK Hins) as [I1 I2].
  unfold estart in I1, I2. cbn [a_base a_off] in I1, I2. rewrite Z.add_0_r in I1, I2. unfold elenZ in I2. rewrite Hne, Un in I2. rewrite Hra in I1, I2.
  pose proof HaC as HaC'. unfold CEIL in HaC'.

  unfold shadow_of in Hsh.
  destruct (split_lit (eadd (mkSrl (kn cs) (fst p) 3) (ELit (shadow_off A)))) as [sb' sk'] eqn:Hss. injection Hsh as -> -> <-.
  assert (Usn : bv_unsigned (edenot E (mkSrl (kn cs) (snd p) 3)) = bv_unsigned (edenot E (snd p)) / 8).
  { rewrite (mkSrl_denot SEGS E _ (kn cs) (snd p) 3 (Z_to_bv 64 3) HK) by (rewrite u64_lit by lia; reflexivity).
    rewrite u_srl64. rewrite u64_lit by lia. reflexivity. }
  rewrite Usn in I2.
  set (S0 := bv_unsigned (edenot E sb) + sk) in *.
  pose proof (u64_range (edenot E (fst p))) as Rb. pose proof (u64_range (edenot E (snd p))) as Rn.
  pose proof (u64_range (edenot E (mkSrl (kn cs) (snd p) 3))) as Rsn.
  assert (HS0 : S0 = shadow_off A + bv_unsigned (edenot E (fst p)) / 8).
  { pose proof (APS.split_lit_denot E _ sb sk Hss) as D. unfold eadd in D. rewrite mkAlu_denot in D. cbn [edenot] in D.
    apply (f_equal bv_unsigned) in D. rewrite u_add64 in D.
    rewrite (mkSrl_denot SEGS E _ (kn cs) (fst p) 3 (Z_to_bv 64 3) HK) in D by (rewrite u64_lit by lia; reflexivity).
    rewrite u_srl64 in D. fold S0 in D.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    rewrite !u64_lit in D by (unfold CEIL in *; lia).
    change (2 ^ (3 mod 64)) with 8 in D.
    rewrite (Z.mod_small (bv_unsigned (edenot E (fst p)) / 8 + shadow_off A)) in D by (unfold CEIL in *; lia).
    unfold CEIL in *. lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }

  assert (BYTE : forall y : word, S0 <= bv_unsigned y < S0 + bv_unsigned (edenot E (snd p)) / 8 ->
            MR E cs model' FULL' y = Some (Z_to_bv 8 0)).
  { intros y Hy.
    assert (Hya : bv_unsigned a <= bv_unsigned y < bv_unsigned a + nZ) by (clear -Hy I1 I2; lia).
    destruct (NEW y Hya) as [N1 N2].
    assert (Hsh2 : in_sh A E cs (bv_unsigned y) = true).
    { unfold in_sh. apply existsb_exists. exists p. split; [exact Hp|]. unfold sh_lo, sh_hi, uE.
      apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt].
      - lia.
      - Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
        Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
    assert (V : VIS E cs model' y = true).
    { unfold vis. rewrite (gp_maps _ _ _ _ _ GPo), (gp_noacc _ _ _ _ _ GPo). cbn [kind_none].
      rewrite in_ivs_cons. cbn [fst snd]. rewrite Un, N1.
      rewrite (proj2 (Z.leb_le (bv_unsigned a) (bv_unsigned y))) by lia.
      rewrite (proj2 (Z.ltb_lt (bv_unsigned y) (bv_unsigned a + nZ))) by lia.
      unfold in_allow. rewrite Hsh2. rewrite !orb_true_r. cbn [andb orb negb]. rewrite ?orb_true_r. reflexivity. }
    unfold Mr, mrestrict, hid. rewrite N2, V. cbn [orb negb].
    rewrite (GM2 y) by (rewrite Un; exact Hya). reflexivity. }
  assert (Hfl : flat E (SA sb sk) (elenZ E (mkSrl (kn cs) (snd p) 3))).
  { unfold flat, estart, elenZ. cbn [a_base a_off]. fold S0. rewrite Usn. unfold CEIL in *.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
  constructor; [|constructor; [|constructor]]; cbn [kentry_ok]; split; try exact Hfl;
    unfold estart, elenZ; cbn [a_base a_off]; fold S0; rewrite Usn.
  - intros d w Hd Hdw. destruct w as [|w']; [reflexivity|].
    apply store_ok_of_all; [rewrite u64_lit by (unfold CEIL in *; lia); unfold CEIL in *; lia|].
    intros x Hx. rewrite u64_lit in Hx by (unfold CEIL in *; lia). unfold wview. rewrite (BYTE x) by lia. discriminate.
  - intros i Hi. apply BYTE. rewrite u64_lit by (unfold CEIL in *; lia). lia.
Qed.

Lemma fixed_pre : forall cs top b off ne nlo nhi E R FULL model,
  CSOK E cs R FULL model ->
  fixed_args A cs top = Some (b, off, ne, nlo, nhi) -> top <= CEIL ->
  let addr := edenot E (reg cs 10) in
  let len := bv_unsigned (edenot E (reg cs 11)) in
  let nZ := page_round_up_Z len in
  let n := Z_to_bv 64 nZ in
  edenot E ne = n /\ bv_unsigned n = nZ /\ estart E (SA b off) = bv_unsigned addr
  /\ bv_unsigned addr mod 4096 = 0 /\ 0 < bv_unsigned addr /\ img_hi A <= bv_unsigned addr
  /\ bv_unsigned addr + nZ <= top
  /\ getr R (Z_to_bv 5 (Z.of_nat 10)) = addr /\ nZ mod 4096 = 0 /\ 0 < nZ <= nhi.
Proof.
  intros cs top b off ne nlo nhi E R FULL model HC HFA Htop addr len nZ n.
  destruct (fixed_args_sound E cs R FULL model top b off ne nlo nhi HC HFA) as (Hsp & HML & Hal & Hpos & Himg & HtopA & R10 & Hflat).
  fold addr in Hal, Hpos, Himg, HtopA, R10.
  destruct (mmap_len_sound E cs R FULL model ne nlo nhi HC HML) as (R11 & Hlen & Hne & Hnlo & HnZ & HnZal & HneE).
  fold len in R11, Hlen, Hne, HnZ, HnZal. fold nZ in Hne, HnZ, HnZal. fold n in Hne.
  pose proof (page_round_up_Z_bounds len ltac:(lia)) as PB. fold nZ in PB. unfold page_size in PB.
  pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ _ HC) as HK.
  destruct (split_flat_estart E _ (kn cs) (reg cs 10) b off ne HK Hsp Hflat) as (Hest & Hfl2 & Hfl3). fold addr in Hest.
  pose proof (u64_range addr) as Ra.
  assert (Un0 : bv_unsigned n = nZ).
  { subst n. apply u64_lit. split; [lia|]. pose proof (u64_range (Z_to_bv 64 nZ)) as Rn. unfold CEIL in Htop. lia. }
  split; [exact Hne|]. split; [exact Un0|]. split; [exact Hest|]. split; [exact Hal|]. split; [exact Hpos|].
  split; [exact Himg|]. split; [lia|]. split; [exact R10|]. split; [exact HnZal | lia].
Qed.

Lemma maps_match_unhole : forall E ms h l, maps_match E ms l <-> maps_match E (unhole ms h) l.
Proof.
  intros E ms h. unfold unhole. induction ms as [|m ms IH]; intros l; [cbn; tauto|].
  cbn [List.map maps_match].
  destruct (is_hole m && amap_eqb m h)%bool eqn:Hc.
  - apply andb_prop in Hc as [Hh _].
    assert (Hf : is_fog m = true) by (unfold is_fog, is_hole in *; destruct (am_kind m); cbn in Hh |- *; congruence).
    rewrite Hf. cbn [is_fog is_tok_kind am_kind am_len].
    split; (intros [H|(iv & l' & H1 & H2 & H3)]; [left; apply IH; exact H | right; exists iv, l'; split; [exact H1|]; split; [exact H2| apply IH; exact H3]]).
  - destruct (is_fog m).
    + split; (intros [H|(iv & l' & H1 & H2 & H3)]; [left; apply IH; exact H | right; exists iv, l'; split; [exact H1|]; split; [exact H2| apply IH; exact H3]]).
    + split; (intros (l' & H1 & H2); exists l'; split; [exact H1 | apply IH; exact H2]).
Qed.

Lemma same_val_sound : forall E M k a b,
  know_ok SEGS E M k -> same_val k a b = true -> bv_unsigned (edenot E a) = bv_unsigned (edenot E b).
Proof.
  intros E M k a b HK H. unfold same_val in H.
  destruct (expr_eqb a b) eqn:He; [apply expr_eqb_eq in He; subst; reflexivity|].
  destruct (lin_ge0 k [(a, 0)] [(b, 0)]) eqn:H1; [|discriminate].
  pose proof (lin_ge0_sound SEGS E M k _ _ HK H1) as X1. pose proof (lin_ge0_sound SEGS E M k _ _ HK H) as X2.
  cbn [xt_den] in X1, X2. lia.
Qed.

Lemma find_hole_sound : forall E M k ms a ne h,
  know_ok SEGS E M k -> find_hole k ms a ne = Some h ->
  In h ms /\ is_hole h = true
  /\ uE E (am_base h) = bv_unsigned (edenot E a) /\ uE E (am_len h) = bv_unsigned (edenot E ne).
Proof.
  intros E M k ms a ne h HK H. unfold find_hole in H. apply find_some in H as [Hin Hc].
  apply andb_prop in Hc as [Hc H2]. apply andb_prop in Hc as [Hh H1].
  split; [exact Hin|]. split; [exact Hh|]. unfold uE.
  split; symmetry; [exact (same_val_sound E M k _ _ HK H1) | exact (same_val_sound E M k _ _ HK H2)].
Qed.

Lemma cs_ok_unhole : forall E cs R FULL model h,
  CSOK E cs R FULL model -> CSOK E (with_maps0 cs (unhole (a_maps cs) h)) R FULL model.
Proof.
  intros E cs R FULL model h HC.
  assert (ELEM : forall m, In m (unhole (a_maps cs) h) ->
            In m (a_maps cs) \/ exists m0, In m0 (a_maps cs) /\ m = AM (am_base m0) (am_len m0) KFOG).
  { intros m Hm. unfold unhole in Hm. apply in_map_iff in Hm as (m0 & Hm0 & Hin).
    destruct (is_hole m0 && amap_eqb m0 h)%bool; [right; exists m0; split; [exact Hin | symmetry; exact Hm0] | left; subst; exact Hin]. }
  destruct HC as [Xregs Xlog Xknow Xhalt Xfds Xfs Xtid Xres Xlimit Xmaps Xholes Xseps Xwf Xbounds Xlazyb Xnasub Xnone Xkinds Xtotsz Xsplit Xbrk Xsbrk Xeager Xabytes Xminv Xzero Xsinv Xisp Xargh Xlazyin Xnaal Xmres Xvdso Xrdr].
  constructor; unfold with_maps0 in *;
    cbn [a_ss a_maps a_totsz a_ylo a_eager a_vis a_ghost a_abytes a_brk a_fd a_tidset kn] in *; try assumption.
  -   apply (proj1 (maps_match_unhole E _ h _)). exact Xmaps.
  -   apply Forall_forall. intros m Hm Hk. destruct (ELEM m Hm) as [Hin|(m0 & Hin & ->)];
      [exact (proj1 (Forall_forall _ _) Xholes m Hin Hk) | cbn in Hk; discriminate].
  -   apply Forall_forall. intros m Hm Hk. destruct (ELEM m Hm) as [Hin|(m0 & Hin & ->)];
      [exact (proj1 (Forall_forall _ _) Xnone m Hin Hk) | cbn in Hk; destruct Hk; discriminate].
  -   apply Forall_forall. intros m Hm Hk. destruct (ELEM m Hm) as [Hin|(m0 & Hin & ->)];
      [exact (proj1 (Forall_forall _ _) Xkinds m Hin Hk) | cbn in Hk; discriminate].
Qed.

Lemma mmap_fixed_grant_cs1 : forall cs ms0 kd (eager : bool) top b off ne nlo nhi E R FULL model model' FULL',
  CSOK E cs R FULL model ->
  fixed_args A cs top = Some (b, off, ne, nlo, nhi) -> top <= CEIL ->
  CSOK E (with_maps0 cs ms0) R FULL model ->
  let addr := edenot E (reg cs 10) in
  let len := bv_unsigned (edenot E (reg cs 11)) in
  let nZ := page_round_up_Z len in
  let n := Z_to_bv 64 nZ in
  region_free (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) addr n = true ->
  (forall m, In m ms0 -> is_hole m = true ->
     bv_unsigned addr + nZ <= uE E (am_base m) \/ uE E (am_base m) + uE E (am_len m) <= bv_unsigned addr) ->
  (bv_unsigned addr + nZ <= KHI \/ a_ylo cs <= bv_unsigned addr) ->
  (eager = true -> a_eager cs + a_abytes cs + nhi <= LIMIT) ->
  (kind_none kd || kind_lazy kd = negb eager)%bool -> is_tok_kind kd = false ->
  grant_post kd addr n model model' -> grant_mem kd addr n FULL FULL' ->
  CSOK E (fixed_cs1 (with_maps0 cs ms0) kd eager ne nhi) (regupd R (Z_to_bv 5 (Z.of_nat 10)) addr) FULL' model'
  /\ (forall x : word, bv_unsigned addr <= bv_unsigned x < bv_unsigned addr + nZ ->
        in_ivs (bv_unsigned x) (vm_maps (m_vmmaps model')) = true
        /\ in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model)) = false /\ argH E x = false).
Proof.
  intros cs ms0 kd eager top b off ne nlo nhi E R FULL model model' FULL' HC HFA Htop HC0 addr len nZ n Hrf Hholes Hside Hbudget Hkind Hkfog GPo GM.
  destruct (fixed_pre cs top b off ne nlo nhi E R FULL model HC HFA Htop) as (Hne & Un & Hest & Hal & Hpos & Himg & HtopA & R10 & HnZal & HnZ).
  fold addr len nZ n in Hne, Un, Hest, Hal, Hpos, Himg, HtopA, R10, HnZal, HnZ.
  assert (HaC : bv_unsigned addr + nZ <= CEIL) by lia.
  assert (HaT : bv_unsigned addr + nZ <= alloc_top (m_vmmaps model)) by (pose proof (alloc_top_cs _ _ _ _ _ _ _ _ _ _ _ _ HC); lia).
  assert (HHULL : bv_unsigned addr + nZ <= img_lo A \/ img_hi A <= bv_unsigned addr) by (right; exact Himg).
  assert (HnZpos : 0 < nZ) by lia.
  pose proof (grant_new_facts E cs R FULL model addr n nZ HC Hrf Un HnZpos HHULL HaT) as NEW.
  destruct (grant_cs1_ok E (with_maps0 cs ms0) R FULL model kd addr n nZ model' FULL'
              (s_regs (a_ss cs)) (regupd R (Z_to_bv 5 (Z.of_nat 10)) addr)
              (if mkind_eqb kd KRWLAZY then flat_map (fun p => shadow_facts A (kn cs) [AM (reg cs 10) ne kd] (fst p) (snd p)) (a_vis cs) else [])
              (reg cs 10) ne nhi eager (a_ylo cs) (nxt cs)
              HC0 Un HnZpos HnZal Hal Hpos HHULL (fun _ => Himg) HaT Hrf GPo GM) as (HC1 & MROUT & MRSAME).
  - apply regs_ok_regupd_same; [exact (co_regs _ _ _ _ _ _ _ _ _ _ _ _ HC) | lia | exact R10].
  - reflexivity.
  - exact Hne.
  - destruct kd; cbn [mkind_eqb]; try constructor.
    change (MR E (with_maps0 cs ms0) model' FULL') with (MR E cs model' FULL').
    eapply shadow_facts_new_ok; [exact HC | exact Un | exact Hne | exact HaC | reflexivity | exact GPo | exact GM |].
    intros x Hx. destruct (NEW x Hx) as (_ & N1 & N2 & _). auto.
  - exact Hkind.
  - exact Hkfog.
  - lia.
  - exact Hbudget.
  - intros Y HY1 HY2 HY3 HY4. cbn [with_maps0 a_ylo] in HY1.
    destruct Hside as [Hlow|Hhigh].
    + exists Y. split; [lia|]. split; [exact HY2|]. split; [exact HY3|].
      apply ledger_split_app_inv in HY4 as [S1 S2]. apply ledger_split_app; [exact S1|]. apply ledger_split_cons; [exact S2|].
      left. rewrite Un, KHI_eq. exact Hlow.
    + exists (Z.min Y (bv_unsigned addr)). split; [lia|]. split; [|split; [lia|]].
      * destruct (Z.min_spec Y (bv_unsigned addr)) as [[_ ->]|[_ ->]]; assumption.
      * apply ledger_split_app_inv in HY4 as [S1 S2].
        apply ledger_split_app; [eapply ledger_split_mono; [exact S1 | lia]|].
        apply ledger_split_cons; [eapply ledger_split_mono; [exact S2 | lia]|]. right. lia.
  - cbn [with_maps0 a_ylo]. lia.
  - cbn [with_maps0 a_maps]. exact Hholes.
  - split; [exact HC1|].
    intros x Hx. destruct (NEW x Hx) as (N0 & N1 & N2 & _). split; [|auto].
    rewrite (gp_maps _ _ _ _ _ GPo), in_ivs_cons. cbn [fst snd]. rewrite Un.
    apply orb_true_iff. left. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

Lemma mmap_fixed_old_facts : forall cs b off ne nlo nhi E R FULL model,
  CSOK E cs R FULL model ->
  fixed_args A cs (Z.min KHI (a_ylo cs)) = Some (b, off, ne, nlo, nhi) ->
  no_fog (a_maps cs) = true ->
  forallb (fun m => ranges_apart_x (kn cs) b off ne (am_base m) 0 (am_len m)) (a_maps cs) = true ->
  let addr := edenot E (reg cs 10) in
  let nZ := page_round_up_Z (bv_unsigned (edenot E (reg cs 11))) in
  CSOK E (with_maps0 cs (a_maps cs)) R FULL model
  /\ region_free (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) addr (Z_to_bv 64 nZ) = true
  /\ (forall m, In m (a_maps cs) -> is_hole m = true ->
        bv_unsigned addr + nZ <= uE E (am_base m) \/ uE E (am_base m) + uE E (am_len m) <= bv_unsigned addr)
  /\ (bv_unsigned addr + nZ <= KHI \/ a_ylo cs <= bv_unsigned addr).
Proof.
  intros cs b off ne nlo nhi E R FULL model HC HFA Hnf Hall addr nZ.
  destruct (fixed_pre cs (Z.min KHI (a_ylo cs)) b off ne nlo nhi E R FULL model HC HFA ltac:(unfold KHI, CEIL; lia)) as (Hne & Un & Hest & Hal & Hpos & Himg & HtopA & R10 & HnZal & HnZ).
  fold addr nZ in Hne, Un, Hest, Hal, Hpos, Himg, HtopA, R10, HnZal, HnZ.
  split; [|split; [|split]].
  - destruct cs; exact HC.
  - eapply region_free_of_apart;
      [exact HC | exact Hnf | exact Hall | exact Hest | unfold elenZ; rewrite Hne; reflexivity | exact Himg |].
    rewrite Un. lia.
  - intros m Hm Hk. exfalso. unfold no_fog in Hnf. pose proof (proj1 (forallb_forall _ _) Hnf m Hm) as X.
    apply negb_true_iff in X. unfold is_fog, is_hole in *. destruct (am_kind m); cbn in X, Hk; congruence.
  - left. lia.
Qed.

Lemma mmap_fixed_hole_facts : forall cs b off ne nlo nhi h E R FULL model,
  CSOK E cs R FULL model ->
  fixed_args A cs CEIL = Some (b, off, ne, nlo, nhi) ->
  find_hole (kn cs) (a_maps cs) (reg cs 10) ne = Some h ->
  forallb (fun m => negb (is_hole m) || ranges_apart_x (kn cs) b off ne (am_base m) 0 (am_len m)) (unhole (a_maps cs) h) = true ->
  let addr := edenot E (reg cs 10) in
  let nZ := page_round_up_Z (bv_unsigned (edenot E (reg cs 11))) in
  CSOK E (with_maps0 cs (unhole (a_maps cs) h)) R FULL model
  /\ region_free (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) addr (Z_to_bv 64 nZ) = true
  /\ (forall m, In m (unhole (a_maps cs) h) -> is_hole m = true ->
        bv_unsigned addr + nZ <= uE E (am_base m) \/ uE E (am_base m) + uE E (am_len m) <= bv_unsigned addr)
  /\ (bv_unsigned addr + nZ <= KHI \/ a_ylo cs <= bv_unsigned addr).
Proof.
  intros cs b off ne nlo nhi h E R FULL model HC HFA Hfh Hap addr nZ.
  destruct (fixed_pre cs CEIL b off ne nlo nhi E R FULL model HC HFA ltac:(lia)) as (Hne & Un & Hest & Hal & Hpos & Himg & HtopA & R10 & HnZal & HnZ).
  fold addr nZ in Hne, Un, Hest, Hal, Hpos, Himg, HtopA, R10, HnZal, HnZ.
  pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ _ HC) as HK.
  destruct (find_hole_sound E _ (kn cs) (a_maps cs) (reg cs 10) ne h HK Hfh) as (Hin & Hh & Hhb & Hhn).
  fold addr in Hhb. rewrite Hne, Un in Hhn.
  destruct (proj1 (Forall_forall _ _) (co_holes _ _ _ _ _ _ _ _ _ _ _ _ HC) h Hin Hh) as [F1 F2].
  rewrite Hhb, Hhn in F1, F2.
  split; [apply cs_ok_unhole; exact HC|]. split; [|split].
  - apply RefNodes.region_free_intro. intros b' s' Hin'. rewrite Un. destruct (F1 (b', s') Hin'); cbn [fst snd] in *; lia.
  - intros m Hm Hk. pose proof (proj1 (forallb_forall _ _) Hap m Hm) as X. cbn beta in X. rewrite Hk in X. cbn [negb orb] in X.
    pose proof (ranges_apart_x_sound SEGS E _ (kn cs) b off ne (am_base m) 0 (am_len m) HK X) as D.
    unfold estart in D at 2 3. cbn [a_base a_off] in D. unfold elenZ in D. rewrite Hest, Hne, Un in D. unfold uE. lia.
  - exact F2.
Qed.

Lemma seps_map_disjoint : forall (f : amap -> word * word) ms m m',
  seps (map f ms) -> In m ms -> In m' ms -> m <> m' -> iv_disjoint (f m) (f m').
Proof.
  intros f ms. induction ms as [|h t IH]; intros m m' Hs Hm Hm' Hne; [destruct Hm|].
  cbn [map] in Hs. inversion Hs as [|p l Hf Hl]; subst.
  destruct Hm as [<-|Hm]; destruct Hm' as [<-|Hm'].
  - exfalso. exact (Hne eq_refl).
  - exact (proj1 (Forall_forall _ _) Hf (f m') (in_map f t m' Hm')).
  - pose proof (proj1 (Forall_forall _ _) Hf (f m) (in_map f t m Hm)) as D. unfold iv_disjoint in *. lia.
  - exact (IH m m' Hl Hm Hm' Hne).
Qed.

Lemma maps_match_disjoint : forall E ms l m m',
  maps_match E ms l -> seps l -> In m ms -> In m' ms -> is_fog m = false -> is_fog m' = false -> m <> m' ->
  iv_disjoint (amap_den E m) (amap_den E m').
Proof.
  intros E ms. induction ms as [|h t IH]; intros l m m' HM Hs Hm Hm' Hf Hf' Hne; [destruct Hm|].
  cbn [maps_match] in HM. destruct (is_fog h) eqn:Hfh.
  - assert (Hmt : In m t) by (destruct Hm as [<-|Hm]; [congruence | exact Hm]).
    assert (Hmt' : In m' t) by (destruct Hm' as [<-|Hm']; [congruence | exact Hm']).
    destruct HM as [HM|(iv & l' & -> & _ & HM)].
    + exact (IH l m m' HM Hs Hmt Hmt' Hf Hf' Hne).
    + inversion Hs as [|p l0 Hfa Hl]; subst. exact (IH l' m m' HM Hl Hmt Hmt' Hf Hf' Hne).
  - destruct HM as (l' & -> & HM). inversion Hs as [|p l0 Hfa Hl]; subst.
    destruct Hm as [<-|Hm]; destruct Hm' as [<-|Hm'].
    + exfalso. exact (Hne eq_refl).
    + exact (proj1 (Forall_forall _ _) Hfa (amap_den E m') (maps_match_In E t l' m' HM Hm' Hf')).
    + pose proof (proj1 (Forall_forall _ _) Hfa (amap_den E m) (maps_match_In E t l' m HM Hm Hf)) as D. unfold iv_disjoint in *. lia.
    + exact (IH l' m m' HM Hl Hm Hm' Hf Hf' Hne).
Qed.

Lemma overlap_sum_contained : forall l (b s : word) lo hi,
  seps l -> In (b, s) l -> bv_unsigned b <= lo -> hi <= bv_unsigned b + bv_unsigned s -> lo <= hi ->
  overlap_sum l lo hi <= hi - lo.
Proof.
  intros l b s lo hi Hs Hin H1 H2 Hlh. induction l as [|p l IH]; [destruct Hin|].
  inversion Hs as [|p' l' Hf Hl]; subst. rewrite overlap_sum_cons. destruct Hin as [->|Hin].
  - pose proof (iv_count_in_rng_le (b, s) lo hi Hlh).
    assert (Z0 : overlap_sum l lo hi = 0); [|lia].
    clear IH Hs. revert Hf Hl. induction l as [|q l IH2]; intros Hf Hl; [reflexivity|]. rewrite overlap_sum_cons.
    apply Forall_cons_iff in Hf as [Hq Hf']. inversion Hl; subst.
    rewrite (IH2 Hf' ltac:(assumption)). rewrite iv_count_in_rng_disjoint; [lia|].
    unfold iv_disjoint, B, S in *. cbn [fst snd] in Hq. lia.
  - pose proof (IH Hl Hin) as IH'. rewrite iv_count_in_rng_disjoint; [lia|].
    pose proof (proj1 (Forall_forall _ _) Hf (b, s) Hin) as D. unfold iv_disjoint, B, S in *. cbn [fst snd] in D. lia.
Qed.

Lemma rekind_den : forall E ms m, map (amap_den E) (rekind ms m) = map (amap_den E) ms.
Proof.
  intros E ms m. unfold rekind. rewrite map_map. apply map_ext. intros m'. destruct (amap_eqb m' m); reflexivity.
Qed.

Lemma in_rekind : forall ms m m', In m' (rekind ms m) ->
  exists m0, In m0 ms /\ ((m0 = m /\ m' = AM (am_base m) (am_len m) KRW) \/ (m0 <> m /\ m' = m0)).
Proof.
  intros ms m m' H. unfold rekind in H. apply in_map_iff in H as (m0 & Hm0 & Hin). exists m0. split; [exact Hin|].
  destruct (amap_eqb m0 m) eqn:He.
  - left. apply APS.amap_eqb_eq in He. subst m0. auto.
  - right. split; [|symmetry; exact Hm0]. intros ->. rewrite amap_eqb_refl in He. discriminate.
Qed.

Lemma covered_maps_subtract : forall l lo hi x,
  ivs_wf l -> lo <= hi ->
  covered (maps_subtract l lo hi) x = (covered l x && negb (in_rng lo hi x))%bool.
Proof. intros. apply (proj2 (proj2 (maps_subtract_sem l lo hi H H0))). Qed.

Inductive slarm := SlE | SlF | SlG | SlM.

Definition sl_nn (s : slarm) : bool := match s with SlG => true | _ => false end.
Definition sl_charge (s : slarm) : bool := match s with SlE | SlM => true | _ => false end.

Record slice_post (s : slarm) (addr n : word) (model model' : Model) : Prop := SP {
  sp_maps : vm_maps (m_vmmaps model') = vm_maps (m_vmmaps model);
  sp_res : vm_reserved (m_vmmaps model') = vm_reserved (m_vmmaps model);
  sp_noacc : vm_noaccess (m_vmmaps model') =
             (if sl_nn s then [(addr, n)] else [])
               ++ maps_subtract (vm_noaccess (m_vmmaps model)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n);
  sp_lazy : m_vm_lazy model' =
            match s with
            | SlM => m_vm_lazy model
            | SlF => (addr, n) :: maps_subtract (m_vm_lazy model) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n)
            | _ => maps_subtract (m_vm_lazy model) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n)
            end;
  sp_mat : m_vm_materialized model' =
           match s with
           | SlM => m_vm_materialized model
           | _ => List.filter (page_outside_range (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n)) (m_vm_materialized model)
           end;
  sp_limit : vm_limit (m_vmmaps model') = vm_limit (m_vmmaps model);
  sp_brk : vm_brk (m_vmmaps model') = vm_brk (m_vmmaps model);
  sp_sbrk : vm_start_brk (m_vmmaps model') = vm_start_brk (m_vmmaps model);
  sp_mbase : vm_mmap_base (m_vmmaps model') = vm_mmap_base (m_vmmaps model);
  sp_halted : m_halted model' = m_halted model;
  sp_fds : m_fds model' = m_fds model;
  sp_fs : m_fs model' = m_fs model;
  sp_tid : m_tid model' = m_tid model;
  sp_isp : vm_init_sp (m_vmmaps model') = vm_init_sp (m_vmmaps model);
  (* for cs_ok's co_vdso and co_rdr *)
  sp_kernel : m_kernel model' = m_kernel model;
  sp_rdr : m_channel_reader model' = m_channel_reader model }.

Definition slice_mem (s : slarm) (addr n : word) (FULL FULL' : word -> option byte) : Prop :=
  (forall x : word, bv_unsigned x < bv_unsigned addr \/ bv_unsigned addr + bv_unsigned n <= bv_unsigned x -> FULL' x = FULL x)
  /\ (forall x : word, bv_unsigned addr <= bv_unsigned x < bv_unsigned addr + bv_unsigned n ->
        FULL' x = if sl_nn s then None else Some (Z_to_bv 8 0)).

Record slice_hyps (E : env) (cs : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model)
       (s : slarm) (m : amap) (addr n : word) (nZ : Z) (model' : Model) (FULL' : word -> option byte) : Prop := SH_ {
  sh_C : CSOK E cs R FULL model;
  sh_m : In m (a_maps cs);
  sh_nf : is_fog m = false;
  sh_Un : bv_unsigned n = nZ;
  sh_pos : 0 < nZ;
  sh_nal : nZ mod 4096 = 0;
  sh_al : bv_unsigned addr mod 4096 = 0;
  sh_in1 : bv_unsigned (edenot E (am_base m)) <= bv_unsigned addr;
  sh_in2 : bv_unsigned addr + nZ <= bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m));
  sh_post : slice_post s addr n model model';
  sh_mem : slice_mem s addr n FULL FULL';
  sh_F : s = SlF -> am_kind m = KRWLAZY;
  sh_nF : s <> SlF -> am_kind m <> KRWLAZY }.

Section Slice.
  Variables (E : env) (cs : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
  Variables (s : slarm) (m : amap) (addr n : word) (nZ : Z) (model' : Model) (FULL' : word -> option byte).
  Hypothesis SH : slice_hyps E cs R FULL model s m addr n nZ model' FULL'.
  Let HC := sh_C _ _ _ _ _ _ _ _ _ _ _ _ SH.
  Let Hm := sh_m _ _ _ _ _ _ _ _ _ _ _ _ SH.
  Let Hnf := sh_nf _ _ _ _ _ _ _ _ _ _ _ _ SH.
  Let Un := sh_Un _ _ _ _ _ _ _ _ _ _ _ _ SH.
  Let HnZpos := sh_pos _ _ _ _ _ _ _ _ _ _ _ _ SH.
  Let HnZal := sh_nal _ _ _ _ _ _ _ _ _ _ _ _ SH.
  Let Hal := sh_al _ _ _ _ _ _ _ _ _ _ _ _ SH.
  Let Hin1 := sh_in1 _ _ _ _ _ _ _ _ _ _ _ _ SH.
  Let Hin2 := sh_in2 _ _ _ _ _ _ _ _ _ _ _ _ SH.
  Let SPo := sh_post _ _ _ _ _ _ _ _ _ _ _ _ SH.
  Let SM := sh_mem _ _ _ _ _ _ _ _ _ _ _ _ SH.
  Let HF := sh_F _ _ _ _ _ _ _ _ _ _ _ _ SH.
  Let HnF := sh_nF _ _ _ _ _ _ _ _ _ _ _ _ SH.

  Let lo := bv_unsigned addr.
  Let hi := bv_unsigned addr + nZ.

  Lemma sl_bounds : 0 < bv_unsigned (edenot E (am_len m)) /\ bv_unsigned (edenot E (am_base m)) mod 4096 = 0
                    /\ bv_unsigned (edenot E (am_len m)) mod 4096 = 0 /\ 0 < bv_unsigned (edenot E (am_base m))
                    /\ (bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m)) <= img_lo A
                        \/ img_hi A <= bv_unsigned (edenot E (am_base m)))
                    /\ bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m)) <= alloc_top (m_vmmaps model).
  Proof.
    pose proof (co_bounds _ _ _ _ _ _ _ _ _ _ _ _ HC) as B.
    exact (proj1 (Forall_forall _ _) B (amap_den E m) (maps_match_In E _ _ m (co_maps _ _ _ _ _ _ _ _ _ _ _ _ HC) Hm Hnf)).
  Qed.

  Lemma sl_lohi : (hi <= img_lo A \/ img_hi A <= lo) /\ hi <= alloc_top (m_vmmaps model) /\ lo < hi /\ hi <= 2 ^ 64
                  /\ lo mod 4096 = 0 /\ hi mod 4096 = 0.
  Proof.
    pose proof sl_bounds as (B1 & B2 & B3 & B0 & B4 & B5). pose proof (alloc_top_cs _ _ _ _ _ _ _ _ _ _ _ _ HC) as AT.
    subst lo hi. unfold CEIL, ATOPMAX in *.
    repeat split; try lia. rewrite Z.add_mod, Hal, HnZal by lia. reflexivity.
  Qed.
  Lemma sl_atop : alloc_top (m_vmmaps model') = alloc_top (m_vmmaps model).
  Proof. apply alloc_top_isp. exact (sp_isp _ _ _ _ _ SPo). Qed.

  Lemma sl_in_maps : forall x : word, lo <= bv_unsigned x < hi -> in_ivs (bv_unsigned x) (vm_maps (m_vmmaps model)) = true.
  Proof.
    intros x Hx. eapply in_ivs_maps_match; [exact (co_maps _ _ _ _ _ _ _ _ _ _ _ _ HC) | exact Hm | exact Hnf |]. subst lo hi. lia.
  Qed.

  Lemma sl_wf' : model_ivs_wf model'.
  Proof.
    pose proof (co_wf _ _ _ _ _ _ _ _ _ _ _ _ HC) as (W1 & W2 & W3 & Wsp). pose proof sl_lohi as (L1 & L2 & L3 & L4 & L5 & L6).
    assert (iv_wf (addr, n)) by (unfold iv_wf, B, S; cbn; subst lo hi; lia).
    unfold model_ivs_wf. rewrite (sp_maps _ _ _ _ _ SPo), (sp_noacc _ _ _ _ _ SPo), (sp_lazy _ _ _ _ _ SPo).
    split; [exact W1|]. split; [|split; [|unfold init_sp_ok in *; rewrite (sp_isp _ _ _ _ _ SPo); exact Wsp]].
    - apply ivs_wf_app; [destruct (sl_nn s); [apply ivs_wf_cons; [assumption | apply ivs_wf_nil] | apply ivs_wf_nil] |].
      apply maps_subtract_wf; [exact W2 | rewrite Un; lia].
    - destruct s; try exact W3; try (apply ivs_wf_cons; [assumption|]); apply maps_subtract_wf; try assumption; rewrite Un; lia.
  Qed.

  Lemma sl_noacc_out : forall x : word, bv_unsigned x < lo \/ hi <= bv_unsigned x ->
    in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model')) = in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model)).
  Proof.
    intros x Hx. pose proof (co_wf _ _ _ _ _ _ _ _ _ _ _ _ HC) as (W1 & W2 & W3 & _).
    rewrite (sp_noacc _ _ _ _ _ SPo), in_ivs_app. rewrite !in_ivs_covered.
    rewrite covered_maps_subtract by (try exact W2; rewrite Un; lia). rewrite Un.
    replace (in_rng (bv_unsigned addr) (bv_unsigned addr + nZ) (bv_unsigned x)) with false
      by (symmetry; unfold in_rng; apply andb_false_iff; subst lo hi; destruct Hx; [left; apply Z.leb_gt | right; apply Z.ltb_ge]; lia).
    destruct (sl_nn s); cbn [app]; [|rewrite andb_true_r; reflexivity].
    rewrite <- in_ivs_covered, in_ivs_cons. cbn [fst snd in_ivs existsb]. rewrite Un.
    replace ((bv_unsigned addr <=? bv_unsigned x) && (bv_unsigned x <? bv_unsigned addr + nZ))%bool with false
      by (symmetry; apply andb_false_iff; subst lo hi; destruct Hx; [left; apply Z.leb_gt | right; apply Z.ltb_ge]; lia).
    cbn [orb]. rewrite andb_true_r. reflexivity.
  Qed.

  Lemma sl_noacc_in : forall x : word, lo <= bv_unsigned x < hi ->
    in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model')) = sl_nn s.
  Proof.
    intros x Hx. pose proof (co_wf _ _ _ _ _ _ _ _ _ _ _ _ HC) as (W1 & W2 & W3 & _).
    rewrite (sp_noacc _ _ _ _ _ SPo), in_ivs_app. rewrite (in_ivs_covered _ (maps_subtract _ _ _)).
    rewrite covered_maps_subtract by (try exact W2; rewrite Un; lia). rewrite Un.
    replace (in_rng (bv_unsigned addr) (bv_unsigned addr + nZ) (bv_unsigned x)) with true
      by (symmetry; unfold in_rng; apply andb_true_intro; subst lo hi; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    cbn [negb]. rewrite andb_false_r, orb_false_r.
    destruct (sl_nn s); cbn [app in_ivs existsb fst snd]; [|reflexivity]. rewrite Un.
    rewrite (proj2 (Z.leb_le _ _)) by (subst lo; lia). rewrite (proj2 (Z.ltb_lt _ _)) by (subst hi; lia). reflexivity.
  Qed.

  Lemma sl_lazy_out : forall x : word, bv_unsigned x < lo \/ hi <= bv_unsigned x ->
    page_in_ranges (page_base x) (m_vm_lazy model') = page_in_ranges (page_base x) (m_vm_lazy model).
  Proof.
    intros x Hx. pose proof (co_wf _ _ _ _ _ _ _ _ _ _ _ _ HC) as (W1 & W2 & W3 & _). pose proof sl_lohi as (L1 & L2 & L3 & L4 & L5 & L6).
    pose proof (page_of_byte_out_aligned x lo hi L5 L6 Hx) as P. subst lo hi.
    rewrite (sp_lazy _ _ _ _ _ SPo). destruct s; try reflexivity.
    - apply page_in_ranges_subtract_out; [exact W3 | rewrite Un; lia | unfold page_size; rewrite Un; lia].
    - rewrite page_in_ranges_cons_out; [| unfold page_size; rewrite Un; lia | rewrite Un; lia].
      apply page_in_ranges_subtract_out; [exact W3 | rewrite Un; lia | unfold page_size; rewrite Un; lia].
    - apply page_in_ranges_subtract_out; [exact W3 | rewrite Un; lia | unfold page_size; rewrite Un; lia].
  Qed.

  Lemma sl_lazy_in : forall x : word, lo <= bv_unsigned x < hi ->
    page_in_ranges (page_base x) (m_vm_lazy model') =
      match s with SlM => page_in_ranges (page_base x) (m_vm_lazy model) | SlF => true | _ => false end.
  Proof.
    intros x Hx. pose proof (co_wf _ _ _ _ _ _ _ _ _ _ _ _ HC) as (W1 & W2 & W3 & _). pose proof sl_lohi as (L1 & L2 & L3 & L4 & L5 & L6).
    destruct (page_of_byte_in_aligned x lo hi L5 L6 Hx) as [P1 P2]. subst lo hi.
    rewrite (sp_lazy _ _ _ _ _ SPo). destruct s; try reflexivity.
    - apply page_in_ranges_subtract_in; [exact W3 | rewrite Un; lia].
    - apply page_in_ranges_cons_in; unfold page_size; rewrite ?Un; lia.
    - apply page_in_ranges_subtract_in; [exact W3 | rewrite Un; lia].
  Qed.

  Lemma sl_vis_out : forall cs1 (x : word), a_vis cs1 = a_vis cs -> (bv_unsigned x < lo \/ hi <= bv_unsigned x) ->
    VIS E cs1 model' x = VIS E cs model x.
  Proof.
    intros cs1 x Hv Hx. unfold vis. rewrite sl_atop, (sp_maps _ _ _ _ _ SPo), (sl_noacc_out x Hx), (sl_lazy_out x Hx), (in_allow_ext E cs cs1 Hv). reflexivity.
  Qed.

  Lemma sl_MR_out : forall cs1 (x : word), a_vis cs1 = a_vis cs -> (bv_unsigned x < lo \/ hi <= bv_unsigned x) ->
    MR E cs1 model' FULL' x = MR E cs model FULL x.
  Proof.
    intros cs1 x Hv Hx. unfold Mr, mrestrict, hid. rewrite (sl_vis_out cs1 x Hv Hx). rewrite (proj1 SM x) by (subst lo hi; rewrite Un; exact Hx). reflexivity.
  Qed.

  Lemma sl_vis_in_E : s = SlE -> forall cs1 (x : word), lo <= bv_unsigned x < hi -> VIS E cs1 model' x = true.
  Proof.
    intros Hs cs1 x Hx. unfold vis. rewrite sl_atop, (sp_maps _ _ _ _ _ SPo), (sl_in_maps x Hx), (sl_noacc_in x Hx), (sl_lazy_in x Hx). subst s.
    cbn. rewrite !orb_true_r. reflexivity.
  Qed.

  Lemma sl_vis_in_G : s = SlG -> forall cs1 (x : word), lo <= bv_unsigned x < hi -> argH E x = false -> VIS E cs1 model' x = false.
  Proof.
    intros Hs cs1 x Hx Ha. pose proof sl_lohi as (L1 & L2 & L3 & L4 & L5 & L6). unfold vis.
    rewrite sl_atop, (sp_maps _ _ _ _ _ SPo), (sl_in_maps x Hx), (sl_noacc_in x Hx). subst s. cbn [sl_nn negb andb].
    replace (in_hull A (bv_unsigned x)) with false by (symmetry; unfold in_hull; apply andb_false_iff; destruct L1; [left; apply Z.leb_gt | right; apply Z.ltb_ge]; lia).
    replace (alloc_top (m_vmmaps model) <=? bv_unsigned x) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
  Qed.

  Lemma sl_vis_in_F : s = SlF -> forall cs1 (x : word), a_vis cs1 = a_vis cs -> lo <= bv_unsigned x < hi -> VIS E cs1 model' x = VIS E cs model x.
  Proof.
    intros Hs cs1 x Hv Hx. unfold vis.
    rewrite sl_atop, (sp_maps _ _ _ _ _ SPo), (sl_in_maps x Hx), (sl_noacc_in x Hx), (sl_lazy_in x Hx), (in_allow_ext E cs cs1 Hv).
    destruct (proj1 (Forall_forall _ _) (co_kinds _ _ _ _ _ _ _ _ _ _ _ _ HC) m Hm (HF Hs) x ltac:(subst lo hi; lia)) as [K1 K2].
    rewrite K1, K2. subst s. reflexivity.
  Qed.

  Lemma sl_eager : eager_used model' <= eager_used model + (if sl_charge s then nZ else 0).
  Proof.
    pose proof (co_wf _ _ _ _ _ _ _ _ _ _ _ _ HC) as Hwf. pose proof Hwf as (W1 & W2 & W3 & _). pose proof sl_lohi as (L1 & L2 & L3 & L4 & L5 & L6).
    rewrite (eager_used_sem model' sl_wf'), (eager_used_sem model Hwf). rewrite (sp_maps _ _ _ _ _ SPo).
    set (C := vm_noaccess (m_vmmaps model) ++ m_vm_lazy model).
    set (C' := vm_noaccess (m_vmmaps model') ++ m_vm_lazy model').
    assert (CEQ : forall x, covered C' x =
              ((sl_nn s && in_rng lo hi x)
               || (covered (vm_noaccess (m_vmmaps model)) x && negb (in_rng lo hi x))
               || match s with
                  | SlM => covered (m_vm_lazy model) x
                  | SlF => in_rng lo hi x || (covered (m_vm_lazy model) x && negb (in_rng lo hi x))
                  | _ => covered (m_vm_lazy model) x && negb (in_rng lo hi x)
                  end)%bool).
    { intros x. subst C'. rewrite (sp_noacc _ _ _ _ _ SPo), (sp_lazy _ _ _ _ _ SPo). rewrite !covered_app.
      rewrite covered_maps_subtract by (try exact W2; rewrite Un; lia). rewrite Un. fold hi. fold lo.
      assert (HD : covered (if sl_nn s then [(addr, n)] else []) x = (sl_nn s && in_rng lo hi x)%bool).
      { destruct (sl_nn s); cbn [covered existsb]; [|reflexivity]. unfold in_iv, B, S. cbn [fst snd]. rewrite Un. fold lo hi. apply orb_false_r. }
      rewrite HD. f_equal.
      assert (SC : lo <= hi) by (unfold lo, hi; lia).
      destruct s; cbn [sl_nn]; rewrite ?covered_maps_subtract by first [exact W3 | exact SC]; try reflexivity.
      unfold covered at 1. cbn [existsb]. fold (covered (maps_subtract (m_vm_lazy model) lo hi) x).
      rewrite covered_maps_subtract by first [exact W3 | exact SC]. unfold in_iv, B, S. cbn [fst snd]. rewrite Un. reflexivity. }
    assert (CC : forall x, covered C x = (covered (vm_noaccess (m_vmmaps model)) x || covered (m_vm_lazy model) x)%bool).
    { intros x. subst C. apply covered_app. }
    assert (MONO : sum_count (fun x => negb (covered C' x)) (vm_maps (m_vmmaps model))
                   <= sum_count (fun x => (negb (covered C x) || (in_rng lo hi x && sl_charge s))%bool) (vm_maps (m_vmmaps model))).
    { apply sum_count_mono. intros x Hx. apply negb_true_iff in Hx. rewrite CEQ in Hx. rewrite CC.
      destruct s; cbn [sl_nn sl_charge] in Hx |- *;
        destruct (in_rng lo hi x), (covered (vm_noaccess (m_vmmaps model)) x), (covered (m_vm_lazy model) x); cbn in Hx |- *; congruence. }
    pose proof (sum_count_or_le (fun x => negb (covered C x)) (fun x => (in_rng lo hi x && sl_charge s)%bool) (vm_maps (m_vmmaps model))) as OR.
    assert (CH : sum_count (fun x => (in_rng lo hi x && sl_charge s)%bool) (vm_maps (m_vmmaps model)) <= (if sl_charge s then nZ else 0)).
    { destruct (sl_charge s).
      - rewrite (sum_count_ext _ (in_rng lo hi)) by (intros; apply andb_true_r).
        pose proof (overlap_sum_contained (vm_maps (m_vmmaps model)) (edenot E (am_base m)) (edenot E (am_len m)) lo hi
                      (co_seps _ _ _ _ _ _ _ _ _ _ _ _ HC) (maps_match_In E _ _ m (co_maps _ _ _ _ _ _ _ _ _ _ _ _ HC) Hm Hnf)
                      ltac:(unfold lo; lia) ltac:(unfold hi; lia) ltac:(unfold lo, hi; lia)) as OV.
        unfold overlap_sum in OV. unfold lo, hi in *. lia.
      - rewrite (sum_count_ext _ (fun _ => false)) by (intros; apply andb_false_r).
        clear. induction (vm_maps (m_vmmaps model)) as [|q l IH]; cbn; [lia|]. unfold iv_count. rewrite zcount_const_false. lia. }
    cbv beta in OR. lia.
  Qed.

  Lemma page_base_aligned : forall p : word, bv_unsigned p mod 4096 = 0 -> page_base p = p.
  Proof.
    intros p Hp. unfold page_base, page_base_of, page_size. apply bv_eq. pose proof (u64_range p).
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    rewrite u64_lit; lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
  Qed.

  Lemma slice_cs1_ok : forall sr' R' k' p nx nhi,
    regs_ok E sr' R' ->
    know_ok SEGS E (MR E cs model' FULL') k' ->
    nZ <= nhi ->
    (sl_charge s = true -> a_eager cs + a_abytes cs + nhi <= LIMIT) ->
    CSOK E (ACS (mk_ss p sr' k' nx)
                (match s with SlF => a_maps cs | _ => rekind (a_maps cs) m end)
                (a_totsz cs) (a_ylo cs)
                (if sl_charge s then a_eager cs + nhi else a_eager cs)
                (a_vis cs) (a_ghost cs) (a_abytes cs) (a_brk cs) (a_fd cs) (a_tidset cs)) R' FULL' model'.
  Proof.
    intros sr' R' k' p nx nhi Hregs Hknow Hnhi Hbudget.
    assert (Es : exists s0, s0 = s) by (exists s; reflexivity). destruct Es as [s0 Es].
    pose proof (co_wf _ _ _ _ _ _ _ _ _ _ _ _ HC) as Hwf. pose proof Hwf as (W1 & W2 & W3 & _).
    pose proof sl_lohi as (L1 & L2 & L3 & L4 & L5 & L6). pose proof sl_bounds as (B1 & B2 & B3 & B0 & B4 & B5).
    pose proof sl_wf' as Hwf'. pose proof sl_eager as EG. pose proof sl_atop as ATOP.
    pose proof (co_seps _ _ _ _ _ _ _ _ _ _ _ _ HC) as SEPS. pose proof (co_maps _ _ _ _ _ _ _ _ _ _ _ _ HC) as MM.
    assert (DISJ := fun m' Hm' Hnf' Hne => maps_match_disjoint E (a_maps cs) _ m m' MM SEPS Hm Hm' Hnf Hnf' Hne).
    assert (DISJ' : forall m', In m' (a_maps cs) -> is_fog m' = false -> m <> m' ->
              bv_unsigned (edenot E (am_base m')) + bv_unsigned (edenot E (am_len m')) <= lo
              \/ hi <= bv_unsigned (edenot E (am_base m'))).
    { intros m' Hm' Hnf' Hne. pose proof (DISJ m' Hm' Hnf' Hne) as D. unfold iv_disjoint, amap_den in D. cbn [fst snd] in D. unfold lo, hi. lia. }
    assert (KNF : forall m', am_kind m' = KNONE \/ am_kind m' = KNONELAZY \/ am_kind m' = KRWLAZY -> is_fog m' = false).
    { intros m' Hk. unfold is_fog. destruct Hk as [-> |[-> | ->]]; reflexivity. }

    assert (NONE : forall m', In m' (a_maps cs) -> m <> m' -> (am_kind m' = KNONE \/ am_kind m' = KNONELAZY) ->
              In (amap_den E m') (vm_noaccess (m_vmmaps model'))).
    { intros m' Hm' Hne Hk. rewrite (sp_noacc _ _ _ _ _ SPo). apply in_app_iff. right.
      assert (Hnf' : is_fog m' = false) by (apply KNF; tauto).
      pose proof (proj1 (Forall_forall _ _) (co_none _ _ _ _ _ _ _ _ _ _ _ _ HC) m' Hm' Hk) as X.
      pose proof (proj1 (Forall_forall _ _) (co_bounds _ _ _ _ _ _ _ _ _ _ _ _ HC) (amap_den E m')
                    (maps_match_In E _ _ m' MM Hm' Hnf')) as (Bm1 & _).
      unfold amap_den in *. apply maps_subtract_keeps; [rewrite Un; lia | exact Bm1 | exact X |].
      cbn [fst snd]. rewrite Un. pose proof (DISJ' m' Hm' Hnf' Hne). unfold lo, hi in *. lia. }

    assert (KINDS : forall m', In m' (a_maps cs) -> am_kind m' = KRWLAZY ->
              forall x : word, bv_unsigned (edenot E (am_base m')) <= bv_unsigned x < bv_unsigned (edenot E (am_base m')) + bv_unsigned (edenot E (am_len m')) ->
                in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model')) = false
                /\ page_in_ranges (page_base x) (m_vm_lazy model') = true).
    { intros m' Hm' Hk x Hx.
      destruct (proj1 (Forall_forall _ _) (co_kinds _ _ _ _ _ _ _ _ _ _ _ _ HC) m' Hm' Hk x Hx) as [K1 K2].
      destruct (Z_lt_le_dec (bv_unsigned x) lo) as [Hlt|Hge]; [|destruct (Z_lt_le_dec (bv_unsigned x) hi) as [Hlt2|Hge2]].
      - rewrite sl_noacc_out, sl_lazy_out by lia. auto.
      -
        assert (Hmm : m = m').
        { destruct (amap_eqb m m') eqn:He; [apply APS.amap_eqb_eq in He; exact He|]. exfalso.
          assert (Hne : m <> m') by (intros ->; rewrite amap_eqb_refl in He; discriminate).
          pose proof (DISJ' m' Hm' ltac:(apply KNF; tauto) Hne). lia. }
        subst m'. rewrite sl_noacc_in, sl_lazy_in by lia.
        destruct s0; rewrite <- Es; cbn [sl_nn]; auto; exfalso; refine (HnF _ Hk); rewrite <- Es; discriminate.
      - rewrite sl_noacc_out, sl_lazy_out by lia. auto. }
    match goal with |- CSOK _ ?c _ _ _ => set (cs1 := c) end.
    assert (HIDOUT : forall x : word, bv_unsigned x < lo \/ hi <= bv_unsigned x -> HID E cs1 model' x = HID E cs model x).
    { intros x Hx. unfold hid. rewrite (sl_vis_out cs1 x eq_refl Hx). reflexivity. }
    assert (HALLOW : ALLOW E cs1 = ALLOW E cs) by reflexivity.
    destruct HC as [Xregs Xlog Xknow Xhalt Xfds Xfs Xtid Xres Xlimit Xmaps Xholes Xseps Xwf Xbounds Xlazyb Xnasub Xnone Xkinds Xtotsz Xsplit Xbrk Xsbrk Xeager Xabytes Xminv Xzero Xsinv Xisp Xargh Xlazyin Xnaal Xmres Xvdso Xrdr].
    constructor; rewrite ?HALLOW; unfold cs1; cbn [a_ss a_maps a_totsz a_ylo a_eager a_vis a_ghost a_abytes a_brk a_fd a_tidset kn s_regs s_log s_know s_next mk_ss]; fold cs1.
    - exact Hregs.
    - reflexivity.
    - unfold Mr. rewrite (hid_ext A argH E cs _ model') by reflexivity. exact Hknow.
    - rewrite (sp_halted _ _ _ _ _ SPo). exact Xhalt.
    - unfold fds_ok in *. rewrite (sp_fds _ _ _ _ _ SPo), (sp_fs _ _ _ _ _ SPo). exact Xfds.
    - rewrite (sp_fs _ _ _ _ _ SPo). exact Xfs.
    - rewrite (sp_tid _ _ _ _ _ SPo). exact Xtid.
    - rewrite (sp_res _ _ _ _ _ SPo). exact Xres.
    - rewrite (sp_limit _ _ _ _ _ SPo). exact Xlimit.
    - rewrite (sp_maps _ _ _ _ _ SPo).
      assert (RK : maps_match E (rekind (a_maps cs) m) (vm_maps (m_vmmaps model))).
      { unfold rekind. apply maps_match_rekind; [|exact Xmaps]. intros m0. destruct (amap_eqb m0 m) eqn:He; [|auto].
        apply APS.amap_eqb_eq in He. subst m0. cbn [am_base am_len]. split; [reflexivity|]. split; [reflexivity|]. rewrite Hnf. reflexivity. }
      destruct s0; rewrite <- Es; first [exact RK | exact Xmaps].
    -
      rewrite (sp_maps _ _ _ _ _ SPo), (sp_res _ _ _ _ _ SPo).
      assert (RKH : Forall (hole_ok E (a_ylo cs) (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model))) (rekind (a_maps cs) m)).
      { unfold rekind. apply Forall_forall. intros m0 HinR Hh. apply in_map_iff in HinR as (m1 & <- & HinR1).
        destruct (amap_eqb m1 m) eqn:He.
        - exfalso. unfold is_hole in Hh. cbn [am_kind] in Hh. discriminate.
        - exact (proj1 (Forall_forall _ _) Xholes m1 HinR1 Hh). }
      destruct s0; rewrite <- Es; first [exact RKH | exact Xholes].
    - rewrite (sp_maps _ _ _ _ _ SPo). exact Xseps.
    - exact Hwf'.
    - rewrite (sp_maps _ _ _ _ _ SPo), ATOP. exact Xbounds.
    -   rewrite (sp_lazy _ _ _ _ _ SPo), ATOP.
      assert (SUB : Forall (fun iv : word * word => img_hi A <= bv_unsigned (fst iv)
                                                   /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= alloc_top (m_vmmaps model))
                      (maps_subtract (m_vm_lazy model) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n))).
      { apply Forall_forall. intros q Hq. destruct (maps_subtract_pieces _ _ _ q W3 Hq) as (r & Hr & R1 & R2 & _).
        pose proof (proj1 (Forall_forall _ _) Xlazyb r Hr) as [Y1 Y2]. split; lia. }
      destruct s0; rewrite <- Es; try exact SUB; try exact Xlazyb. apply Forall_cons; [|exact SUB].

      destruct (proj1 (Forall_forall _ _) Xkinds m Hm (HF (eq_sym Es)) addr ltac:(unfold lo, hi in *; lia)) as [_ K2].
      pose proof (page_in_ranges_lo addr _ _ _ Xlazyb K2) as P1.
      cbn [fst snd]. unfold lo, hi in *. rewrite Un. split; lia.
    -   intros z Hz. rewrite (sp_maps _ _ _ _ _ SPo). rewrite (sp_noacc _ _ _ _ _ SPo), in_ivs_app in Hz.
      apply orb_prop in Hz as [Hz|Hz].
      + destruct (sl_nn s); [|discriminate]. rewrite in_ivs_cons in Hz. cbn [fst snd in_ivs existsb] in Hz. rewrite orb_false_r in Hz.
        apply andb_prop in Hz as [Z1 Z2]. apply Z.leb_le in Z1. apply Z.ltb_lt in Z2.
        eapply in_ivs_maps_match; [exact Xmaps | exact Hm | exact Hnf |]. unfold lo, hi in *. lia.
      + apply Xnasub. rewrite in_ivs_covered in Hz |- *. rewrite covered_maps_subtract in Hz by (try exact W2; rewrite Un; lia).
        apply andb_prop in Hz as [Hz _]. exact Hz.
    -   apply Forall_forall. intros m' Hm' Hk'. destruct s0; rewrite <- Es in Hm'.
      2: { apply NONE; [exact Hm' | | exact Hk']. intros <-. rewrite (HF (eq_sym Es)) in Hk'. destruct Hk'; discriminate. }
      all: destruct (in_rekind _ _ _ Hm') as (m0 & Hm0 & [[-> ->]|[Hne ->]]); [cbn in Hk'; destruct Hk'; discriminate|];
           apply NONE; [exact Hm0 | congruence | exact Hk'].
    -   apply Forall_forall. intros m' Hm' Hk'. destruct s0; rewrite <- Es in Hm'.
      2: { apply KINDS; assumption. }
      all: destruct (in_rekind _ _ _ Hm') as (m0 & Hm0 & [[-> ->]|[Hne ->]]); [cbn in Hk'; discriminate|];
           apply KINDS; assumption.
    - rewrite (sp_res _ _ _ _ _ SPo), (sp_maps _ _ _ _ _ SPo). exact Xtotsz.
    - rewrite (sp_res _ _ _ _ _ SPo), (sp_maps _ _ _ _ _ SPo), (sp_mbase _ _ _ _ _ SPo). exact Xsplit.
    - rewrite (sp_brk _ _ _ _ _ SPo). exact Xbrk.
    - rewrite (sp_brk _ _ _ _ _ SPo), (sp_sbrk _ _ _ _ _ SPo). exact Xsbrk.
    -   destruct (sl_charge s); lia.
    - exact Xabytes.
    -   destruct Xminv as [N1 N2 N3 N4 N5].
      assert (MAT : forall q, In q (m_vm_materialized model') -> In q (m_vm_materialized model)
                      /\ (s <> SlM -> bv_unsigned q < lo \/ hi <= bv_unsigned q)).
      { intros q Hq. pose proof (sp_mat _ _ _ _ _ SPo) as SMAT. destruct s0; rewrite <- Es in SMAT; rewrite SMAT in Hq; try (split; [exact Hq | congruence]).
        all: apply filter_In in Hq as [Hq Ho]; split; [exact Hq|]; intros _;
             unfold page_outside_range in Ho; apply negb_true_iff in Ho; apply andb_false_iff in Ho as [Ho|Ho];
             [apply Z.leb_gt in Ho | apply Z.ltb_ge in Ho]; unfold lo, hi; rewrite <- ?Un; lia. }
      constructor; rewrite ?(sp_limit _ _ _ _ _ SPo).
      + pose proof (sp_mat _ _ _ _ _ SPo) as SMAT. destruct s0; rewrite <- Es in SMAT; rewrite SMAT; try apply NoDup_filter; exact N1.
      + intros q Hq. apply N2. apply MAT. exact Hq.
      + intros q Hq. apply N3. apply MAT. exact Hq.
      + intros q Hq. destruct (MAT q Hq) as [Hq0 Hout]. pose proof (N4 q Hq0) as L0.
        pose proof (sl_lazy_out q) as LO. pose proof (sp_lazy _ _ _ _ _ SPo) as SL.
        destruct s0; rewrite <- Es in SL, Hout; [| | | rewrite SL; exact L0].
        all: specialize (Hout ltac:(discriminate)); rewrite <- (page_base_aligned q (N2 q Hq0)); rewrite LO by exact Hout;
             rewrite page_base_aligned by exact (N2 q Hq0); exact L0.
      + destruct (sl_charge s); [specialize (Hbudget eq_refl)|]; lia.
    -   intros x Hh Hmx Hna Hlz Hgh.
      destruct (Z_lt_le_dec (bv_unsigned x) lo) as [Hlt|Hge]; [|destruct (Z_lt_le_dec (bv_unsigned x) hi) as [Hlt2|Hge2]].
      + rewrite (proj1 SM x) by (unfold lo in *; lia). rewrite HIDOUT in Hh by lia. rewrite (sp_maps _ _ _ _ _ SPo) in Hmx.
        rewrite sl_noacc_out in Hna by lia. rewrite sl_lazy_out in Hlz by lia. exact (Xzero x Hh Hmx Hna Hlz Hgh).
      + rewrite sl_noacc_in in Hna by lia. rewrite (proj2 SM x) by (unfold lo, hi in *; rewrite Un; lia). rewrite Hna. reflexivity.
      + rewrite (proj1 SM x) by (unfold hi in *; rewrite Un; lia). rewrite HIDOUT in Hh by lia. rewrite (sp_maps _ _ _ _ _ SPo) in Hmx.
        rewrite sl_noacc_out in Hna by lia. rewrite sl_lazy_out in Hlz by lia. exact (Xzero x Hh Hmx Hna Hlz Hgh).
    -   eapply SINV_frame; [|exact Xsinv]. intros x Hx. apply (proj1 SM). pose proof (Xargh _ Hx). unfold hi in *. rewrite Un. lia.
    -   rewrite (sp_isp _ _ _ _ _ SPo). exact Xisp.
    -   rewrite ATOP. exact Xargh.
    -   apply (lazy_in_maps_of model model' Xlazyin); [intros e He; rewrite (sp_maps _ _ _ _ _ SPo); exact He|].
      intros iv Hiv Hpos. rewrite (sp_lazy _ _ _ _ _ SPo) in Hiv. rewrite (sp_maps _ _ _ _ _ SPo).
      assert (PIECE : In iv (maps_subtract (m_vm_lazy model) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n)) ->
                exists r, In r (m_vm_lazy model) /\ bv_unsigned (fst r) <= bv_unsigned (fst iv)
                          /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= bv_unsigned (fst r) + bv_unsigned (snd r)).
      { intros Hq. destruct (maps_subtract_pieces _ _ _ iv W3 Hq) as (r & Hr & R1 & R2 & _). exists r. auto. }
      destruct s0; rewrite <- Es in Hiv; [left; exact (PIECE Hiv) | | left; exact (PIECE Hiv) | left; exists iv; split; [exact Hiv | lia]].
      destruct Hiv as [<- | Hiv]; [|left; exact (PIECE Hiv)].
      right. exists (amap_den E m). split; [exact (maps_match_In E _ _ m MM Hm Hnf)|]. unfold amap_den. cbn [fst snd]. rewrite Un. lia.
    -   rewrite (sp_noacc _ _ _ _ _ SPo). apply Forall_app. split.
      + destruct (sl_nn s); [apply Forall_cons; [cbn [fst snd]; rewrite Un; split; [assumption| split; [assumption| lia]] | apply Forall_nil] | apply Forall_nil].
      + apply maps_subtract_aligned_pos; [exact W2 | exact Xnaal | exact L5 | rewrite Un; exact L6].
    - (* the slice changes no map's range *)
      rewrite (sp_maps _ _ _ _ _ SPo), (sp_res _ _ _ _ _ SPo). exact Xmres.
    - (* co_vdso (the same) *)
      rewrite (sp_res _ _ _ _ _ SPo), (sp_kernel _ _ _ _ _ SPo),
        (vdso_top_eq _ _ (sp_mbase _ _ _ _ _ SPo) (sp_isp _ _ _ _ _ SPo)).
      exact Xvdso.
    - (* co_rdr (the same) *)
      rewrite (sp_rdr _ _ _ _ _ SPo). exact Xrdr.
  Qed.

End Slice.

Lemma kn_unfill_clip_ok : forall E M M' k b off ne,
  know_ok SEGS E M k ->
  (estart E (SA b off) + elenZ E ne <= img_lo A \/ img_hi A <= estart E (SA b off)) ->
  (forall x : word, bv_unsigned x < estart E (SA b off) \/ estart E (SA b off) + elenZ E ne <= bv_unsigned x -> M' x = M x) ->
  know_ok SEGS E M' (kimg_clip A (kn_unfill k b off ne)).
Proof.
  intros E M M' k b off ne HK Hhull Hout.
  pose proof (kimg_clip_in_hull' (kn_unfill k b off ne)) as Hh.
  unfold know_ok. apply Forall_forall. intros K Hin.
  pose proof (proj1 (Forall_forall _ _) Hh K Hin) as HKh.
  apply kimg_clip_incl in Hin. unfold kn_unfill in Hin. apply filter_In in Hin as [Hin Hkeep].
  pose proof (proj1 (Forall_forall _ _) HK K Hin) as HKK.
  eapply kentry_keep_sem'; [exact HKK | | exact Hout].
  apply orb_prop in Hkeep as [Himg|Hap].
  - destruct K; try discriminate. unfold kfoot_apart, kfoot. cbn in HKh. lia.
  - rewrite APS.kentry_apart_bp_eq in Hap. eapply kentry_apart_b_sem'; [exact HK | exact Hap].
Qed.

Lemma kn_rezero_ok_gen : forall E M M' k b off ne,
  know_ok SEGS E M k ->
  (estart E (SA b off) + elenZ E ne <= img_lo A \/ img_hi A <= estart E (SA b off)) ->
  (forall x : word, bv_unsigned x < estart E (SA b off) \/ estart E (SA b off) + elenZ E ne <= bv_unsigned x -> M' x = M x) ->
  (forall x : word, estart E (SA b off) <= bv_unsigned x < estart E (SA b off) + elenZ E ne -> M x <> None -> M' x = Some (Z_to_bv 8 0)) ->
  forall K, In K (kn_rezero k b off ne) ->
    match K with KImg lo hi => img_lo A <= lo /\ hi <= img_hi A | _ => True end ->
    kentry_ok SEGS E M' K.
Proof.
  intros E M M' k b off ne HK Hhull Hout Hin0 K Hin HKh.
  assert (DEF : forall x : word, M x <> None -> M' x <> None).
  { intros x Hx. destruct (Z_lt_le_dec (bv_unsigned x) (estart E (SA b off))); [rewrite Hout by lia; exact Hx|].
    destruct (Z_lt_le_dec (bv_unsigned x) (estart E (SA b off) + elenZ E ne)); [rewrite (Hin0 x ltac:(lia) Hx); discriminate | rewrite Hout by lia; exact Hx]. }
  assert (ZERO : forall x : word, M x = Some (Z_to_bv 8 0) -> M' x = Some (Z_to_bv 8 0)).
  { intros x Hx. destruct (Z_lt_le_dec (bv_unsigned x) (estart E (SA b off))); [rewrite Hout by lia; exact Hx|].
    destruct (Z_lt_le_dec (bv_unsigned x) (estart E (SA b off) + elenZ E ne)); [apply Hin0; [lia | rewrite Hx; discriminate] | rewrite Hout by lia; exact Hx]. }
  unfold kn_rezero in Hin. apply filter_In in Hin as [Hin Hkeep].
  pose proof (proj1 (Forall_forall _ _) HK K Hin) as HKK.
  destruct K as [[kb kk] w v|[kb kk] l|[kb kk] l bk|ilo ihi|e mm|e rlo rhi|[kb kk] l|a1 n1 a2 n2|[kb kk] l fc|[kb kk] l];
    try (rewrite APS.kentry_apart_bp_eq in Hkeep; eapply kentry_keep_sem'; [exact HKK | eapply kentry_apart_b_sem'; [exact HK | exact Hkeep] | exact Hout]).
  -   cbn [kentry_ok] in HKK |- *. destruct HKK as [Hfl Hz]. split; [exact Hfl|]. intros i Hi. apply ZERO. apply Hz. exact Hi.
  -   eapply kentry_keep_sem'; [exact HKK | | exact Hout]. unfold kfoot_apart, kfoot. lia.
  - exact HKK.
  - exact HKK.
  -   cbn [kentry_ok] in HKK |- *. destruct HKK as [Hfl Hs]. split; [exact Hfl|]. intros d mm Hd Hdm. eapply store_ok_mono; [exact DEF | apply Hs; assumption].
  - exact HKK.
  -   cbn [kentry_ok] in HKK |- *. destruct HKK as [Hfl Hz]. split; [exact Hfl|]. intros i Hi. apply DEF. apply Hz. exact Hi.
Qed.

Lemma kn_rezero_clip_ok : forall E M M' k b off ne,
  know_ok SEGS E M k ->
  (estart E (SA b off) + elenZ E ne <= img_lo A \/ img_hi A <= estart E (SA b off)) ->
  (forall x : word, bv_unsigned x < estart E (SA b off) \/ estart E (SA b off) + elenZ E ne <= bv_unsigned x -> M' x = M x) ->
  (forall x : word, estart E (SA b off) <= bv_unsigned x < estart E (SA b off) + elenZ E ne -> M x <> None -> M' x = Some (Z_to_bv 8 0)) ->
  know_ok SEGS E M' (kimg_clip A (kn_rezero k b off ne)).
Proof.
  intros E M M' k b off ne HK Hhull Hout Hin0. pose proof (kimg_clip_in_hull' (kn_rezero k b off ne)) as Hh.
  unfold know_ok. apply Forall_forall. intros K Hin. pose proof (proj1 (Forall_forall _ _) Hh K Hin) as HKh.
  apply kimg_clip_incl in Hin. apply (kn_rezero_ok_gen E M M' k b off ne HK Hhull Hout Hin0 K Hin). destruct K; try exact I. exact HKh.
Qed.

Lemma kn_rezero_hull_ok : forall E M M' k b off ne,
  know_ok SEGS E M k -> kimg_in_hull A k ->
  (estart E (SA b off) + elenZ E ne <= img_lo A \/ img_hi A <= estart E (SA b off)) ->
  (forall x : word, bv_unsigned x < estart E (SA b off) \/ estart E (SA b off) + elenZ E ne <= bv_unsigned x -> M' x = M x) ->
  (forall x : word, estart E (SA b off) <= bv_unsigned x < estart E (SA b off) + elenZ E ne -> M x <> None -> M' x = Some (Z_to_bv 8 0)) ->
  know_ok SEGS E M' (kn_rezero k b off ne).
Proof.
  intros E M M' k b off ne HK Hh Hhull Hout Hin0.
  unfold know_ok. apply Forall_forall. intros K Hin.
  assert (Hin' : In K k) by (unfold kn_rezero in Hin; apply filter_In in Hin as [Hin _]; exact Hin).
  pose proof (proj1 (Forall_forall _ _) Hh K Hin') as HKh.
  apply (kn_rezero_ok_gen E M M' k b off ne HK Hhull Hout Hin0 K Hin). destruct K; try exact I. exact HKh.
Qed.

Lemma kimg_in_hull_cons2 : forall K1 K2 k,
  match K1 with KImg _ _ => False | _ => True end -> match K2 with KImg _ _ => False | _ => True end ->
  kimg_in_hull A k -> kimg_in_hull A (K1 :: K2 :: k).
Proof.
  ltac2:(KReplay.run1z (kr_t_AsanNodesMmLib ()) [] "##I,p%1p'2g01C_S10Q10g002;Q10O1Q10p-0f2g00O2S11Q!s%$g00^9S12Q!s7'!s%+i202K1i211ai221wi231vi241ni252k0i262loi272hii281ei291mi2:2a1i2;2n1i2<2a2i2=2n2i2>1cn01120000:301211221232!s1%4!s9&412520126127201281293!s-%!s9'11244012:12;12<12=!sb,>!sG'!ue'!uI-!u[8?2K2!tf$?!tf~!tf-g01E<S13p,1Af2O2g01F`S14Q!wu$!u+&0Q!wf-9AS15g0054S16g015iS17p,1AO1f1O2Q16f0g0182S18!s=%O2O2S19!ue7@1K!ud$@!ud~!ud-pB012@S1:f5g00?`S1;Q10f4f3O3S1<!uh7!wn8!yP~!yP;!tN/9!t`:!vd~!vd/S1=i2A2H1pB112Af5g01GAS1>g00o:S1?g01H]S1@!yG$1J8S1AQ16g009\S1BQ!yE'O2S1CQ!yc$<3S1Dg003;S1Eg00l7S1F!sO+g00;3S1Gg0011S1HQ!s%Cg001VS1IO1!s$;S1JO2Q1BO3S1KQ15Q1DQ1EQ1FQ!zt'Q!sH-LQ16!s?+g01?TO2S1MO2S1NO2S1O!wK$CQ1OQ!ua$Q1Bg01JUS1P!ua,Q!s?$P!uI+:VQ1G!t~$!tv$Q!uV$WbS1RQ!s%,!sD'!s$+!|Z$S!t>$QQ1S!t>$KQ1N!s8$!s/%AQ1LQ1M!s8$LQ1Mg01<7i2B2H7!{g$Bi2C2H0!s2$Cf0O5i2D2H6!s6$Di2E2H5!s2$Ef2O5i2F2H!|G%Fi2G2H3!s2$Gp,:SHADOW_ok'O!sW%Ci2H1H!s1$Hp,8HULL!sD%S1T!s<$AS1U!s/$!sk%2!s+$1f2f1f0O3Q1>Q1@Q!sI&!tB%1!sA$2S1V!sD'?!sG'5!sM0!sj+E!s%$2!u}$!wX%5!w?$!#4R&2!#4R$1Q!#4M-!x'-!vt%!sZ14!sZ%3!sZ2!wG2!sZ16!sZ%5!sZ2!wi2!sZ18!sZ%7!sZ2!x3&L1!sS0:O2S1WQ16f9!sV-S1Xg00LgS1YQ1W!sx%YQ1Xf8O2O!vK%B!ws%f0!w}&D!s+$!x\$!s0$F!s+$!xP9!s+$!xK3Z!s<$A!s+$!yy%6!w}%!ww$E!ww'9!s+$8!sA1!sD+!s_&!sJ&!x=+!xf+!y2/=!s+$<!s+$;!s+$:f3!sZ&4!sQ'!t$+>!s+$!y?4Vi2I1kn0112I000:31!#67+!s1%4!s9&412I21!#5|%1!#67%1!#67+!sL&41!#67/!sb+>!sG'f2O1Q!#<J%:f4f3!#9gP!#>Q~!#>Q,Q1=i2J2H2pB112Jf!vo%?!vr$1Q!~$&JS1[!s/$!~$@[!w@0!~$&\!~$-!sG%!~$C!yv%J!s+$!yv8!sm%!yv;[!s_/!sJ&!t3+\!yv1!sR%!yvK!sT%!yv:\!yq~!yq51O1f0O6O6Q!#CS$Q!#@i$5Q1<O3O2ei2K2Hk!tr$K!vm-!}k%I!s+$?!s+$0o").
Qed.

Lemma vis_add_slice_ok : forall E cs1 cs2 (ea : expr) b off ne R FULL' model' (lo nZ : Z),
  CSOK E cs1 R FULL' model' ->
  vis_add A LIMIT cs1 ea ne (KWr (SA b off) ne :: KZero (SA b off) ne :: kn cs1) = Some cs2 ->
  kimg_in_hull A (kn cs1) ->
  uE E ea = lo -> estart E (SA b off) = lo -> elenZ E ne = nZ -> 0 <= lo -> 0 < nZ -> lo + nZ <= ATOPMAX ->
  (forall x : word, lo <= bv_unsigned x < lo + nZ ->
     in_ivs (bv_unsigned x) (vm_maps (m_vmmaps model')) = true
     /\ in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model')) = false
     /\ argH E x = false /\ FULL' x = Some (Z_to_bv 8 0)) ->
  CSOK E cs2 R FULL' model'.
Proof.
  intros E cs1 cs2 ea b off ne R FULL' model' lo nZ HC1 Hva Hkh Hea Hest Hne Hlo HnZ Hhi NEW.
  eapply vis_add_sound'; [exact Hva | exact HC1 |].
  destruct (vis_add_inv cs1 ea ne _ cs2 Hva) as (nhi & Hnhi & Ecs2).
  assert (BYTE : forall x : word, lo <= bv_unsigned x < lo + nZ -> MR E cs2 model' FULL' x = Some (Z_to_bv 8 0)).
  { intros x Hx. destruct (NEW x Hx) as (N1 & N2 & N3 & N4).
    unfold Mr, mrestrict, hid. rewrite N3. cbn [orb]. unfold vis. rewrite N1, N2. cbn [negb andb].
    assert (Hal : in_allow A E cs2 (bv_unsigned x) = true).
    { unfold in_allow, in_vis. rewrite Ecs2. cbn [a_vis existsb fst snd]. rewrite Hea. unfold uE. fold (elenZ E ne). rewrite Hne.
      rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity. }
    rewrite Hal, !orb_true_r. cbn [negb]. exact N4. }
  assert (Hfl : flat E (SA b off) (elenZ E ne)) by (unfold flat; rewrite Hest, Hne; unfold ATOPMAX in Hhi; lia).
  constructor; [|constructor].
  - cbn [kentry_ok]. split; [exact Hfl|]. rewrite Hest, Hne. intros d w' Hd Hdw. destruct w' as [|w'']; [reflexivity|].
    apply store_ok_of_all; [rewrite u64_lit by (unfold ATOPMAX in Hhi; lia); unfold ATOPMAX in Hhi; lia|].
    intros x Hx. rewrite u64_lit in Hx by (unfold ATOPMAX in Hhi; lia). unfold wview. rewrite (BYTE x) by lia. discriminate.
  - cbn [kentry_ok]. split; [exact Hfl|]. rewrite Hest, Hne. intros i Hi. apply BYTE. rewrite u64_lit by (unfold ATOPMAX in Hhi; lia). lia.
  - pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ _ HC1) as HK1. unfold Mr in HK1 |- *.
    eapply know_ok_unhide'; [apply H_off_segments_cs' | exact Hkh | | | exact HK1].
    + intros y Hy. rewrite Ecs2 in Hy. eapply hid_cons_sub. exact Hy.
    + intros y Hy. apply hid_hull'. exact Hy.
Qed.

Lemma find_containing_sound : forall E M k ms kinds b off ne m,
  know_ok SEGS E M k -> find_containing k ms kinds b off ne = Some m ->
  In m ms /\ (In (am_kind m) kinds /\ is_fog m = false)
  /\ bv_unsigned (edenot E (am_base m)) <= estart E (SA b off)
  /\ estart E (SA b off) + elenZ E ne <= bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m)).
Proof.
  intros E M k ms kinds b off ne m HK Hf. unfold find_containing in Hf. apply find_some in Hf as [Hin Hb].
  apply andb_prop in Hb as [Hk Hins]. apply andb_prop in Hk as [Hnf Hk]. apply negb_true_iff in Hnf.
  apply existsb_exists in Hk as (k0 & Hk0 & Hkk). apply APS.mkind_eqb_eq in Hkk. subst k0.
  pose proof (xinside_sound SEGS E M k b off ne (am_base m) 0 (am_len m) HK Hins) as [I1 I2].
  unfold estart in I1, I2 |- *. cbn [a_base a_off] in *. unfold elenZ in *. repeat split; try assumption; lia.
Qed.

Lemma slice_args : forall E cs R FULL model b off ne nlo nhi kinds m,
  CSOK E cs R FULL model ->
  fixed_args_in cs ATOPMAX = Some (b, off, ne, nlo, nhi) ->
  find_containing (kn cs) (a_maps cs) kinds b off ne = Some m ->
  let addr := edenot E (reg cs 10) in
  let len := bv_unsigned (edenot E (reg cs 11)) in
  let nZ := page_round_up_Z len in
  let n := Z_to_bv 64 nZ in
  In m (a_maps cs) /\ (In (am_kind m) kinds /\ is_fog m = false)
  /\ getr R (Z_to_bv 5 (Z.of_nat 10)) = addr /\ getr R (Z_to_bv 5 (Z.of_nat 11)) = Z_to_bv 64 len /\ 0 < len < 2 ^ 64
  /\ edenot E ne = n /\ bv_unsigned n = nZ /\ 0 < nZ /\ nZ <= nhi /\ nZ mod 4096 = 0
  /\ bv_unsigned addr mod 4096 = 0 /\ 0 < bv_unsigned addr /\ (bv_unsigned addr + nZ <= img_lo A \/ img_hi A <= bv_unsigned addr)
  /\ estart E (SA b off) = bv_unsigned addr
  /\ bv_unsigned (edenot E (am_base m)) <= bv_unsigned addr
  /\ bv_unsigned addr + nZ <= bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m))
  /\ bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m)) <= alloc_top (m_vmmaps model)
  /\ map_contains (vm_maps (m_vmmaps model)) addr n = true
  /\ region_free (vm_reserved (m_vmmaps model)) addr n = true
  /\ overlap_sum (vm_maps (m_vmmaps model)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n) <= nZ.
Proof.
  intros E cs R FULL model b off ne nlo nhi kinds m HC HFA Hf addr len nZ n.
  pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ _ HC) as HK.
  destruct (fixed_args_in_sound E cs R FULL model ATOPMAX b off ne nlo nhi HC HFA) as (Hsp & HML & Hal & Hpos & Htop & R10 & _).
  destruct (mmap_len_sound E cs R FULL model ne nlo nhi HC HML) as (R11 & Hlen & Hne & Hnlo & HnZ & HnZal & _).
  fold addr in Hal, Hpos, Htop, R10. fold len in R11, Hlen, Hne, HnZ, HnZal. fold nZ in Hne, HnZ, HnZal. fold n in Hne.
  destruct (find_containing_sound E _ (kn cs) (a_maps cs) kinds b off ne m HK Hf) as (Hm & [Hkind Hnf] & I1 & I2).
  pose proof (co_bounds _ _ _ _ _ _ _ _ _ _ _ _ HC) as HB.
  pose proof (maps_match_In E _ _ m (co_maps _ _ _ _ _ _ _ _ _ _ _ _ HC) Hm Hnf) as HIN.
  pose proof (proj1 (Forall_forall _ _) HB (amap_den E m) HIN) as (B1 & B2 & B3 & B0 & B4 & B5). cbn [amap_den fst snd] in B1, B2, B3, B0, B4, B5.
  pose proof (u64_range (edenot E (am_base m))) as Rb. pose proof (alloc_top_cs _ _ _ _ _ _ _ _ _ _ _ _ HC) as AT. unfold CEIL, ATOPMAX in AT.
  assert (Hest : bv_unsigned addr = estart E (SA b off)).
  { unfold addr. apply (APS.u_of_split E (reg cs 10) b off Hsp). unfold elenZ in I2. pose proof (u64_range (edenot E ne)). lia. }
  unfold elenZ in I2. rewrite Hne in I2.
  pose proof (page_round_up_Z_bounds len ltac:(lia)) as PB. fold nZ in PB. unfold page_size in PB.
  assert (Un : bv_unsigned n = nZ).
  { unfold n. apply u64_lit. pose proof (u64_range (Z_to_bv 64 nZ)). fold n in H. unfold ATOPMAX in Htop. lia. }
  rewrite Un in I2.
  assert (Hmc : map_contains (vm_maps (m_vmmaps model)) addr n = true).
  { eapply map_contains_intro; [exact HIN | lia | rewrite Un; lia]. }

  assert (Himg : bv_unsigned addr + nZ <= img_lo A \/ img_hi A <= bv_unsigned addr) by lia.
  split; [exact Hm|]. split; [split; [exact Hkind | exact Hnf]|].
  repeat (split; [first [assumption | lia | symmetry; assumption] |]).
  split; [eapply (reserved_free_inside E cs R FULL model (amap_den E m) addr n HC HIN); cbn [amap_den fst snd]; [lia | rewrite Un; lia] |].
  rewrite Un. pose proof (overlap_sum_contained (vm_maps (m_vmmaps model)) (edenot E (am_base m)) (edenot E (am_len m)) (bv_unsigned addr) (bv_unsigned addr + nZ)
    (co_seps _ _ _ _ _ _ _ _ _ _ _ _ HC) HIN ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Record dest_post (addr n : word) (model model' : Model) : Prop := DP_ {
  dp_maps : vm_maps (m_vmmaps model') = maps_subtract (vm_maps (m_vmmaps model)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n);
  dp_res : vm_reserved (m_vmmaps model') = vm_reserved (m_vmmaps model);
  dp_noacc : vm_noaccess (m_vmmaps model') = maps_subtract (vm_noaccess (m_vmmaps model)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n);
  dp_lazy : m_vm_lazy model' = maps_subtract (m_vm_lazy model) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n);
  dp_mat : m_vm_materialized model' = List.filter (page_outside_range (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n)) (m_vm_materialized model);
  dp_limit : vm_limit (m_vmmaps model') = vm_limit (m_vmmaps model);
  dp_brk : vm_brk (m_vmmaps model') = vm_brk (m_vmmaps model);
  dp_sbrk : vm_start_brk (m_vmmaps model') = vm_start_brk (m_vmmaps model);
  dp_mbase : vm_mmap_base (m_vmmaps model') = vm_mmap_base (m_vmmaps model);
  dp_halted : m_halted model' = m_halted model;
  dp_fds : m_fds model' = m_fds model;
  dp_fs : m_fs model' = m_fs model;
  dp_tid : m_tid model' = m_tid model;
  dp_isp : vm_init_sp (m_vmmaps model') = vm_init_sp (m_vmmaps model);
  (* for cs_ok's co_vdso and co_rdr *)
  dp_kernel : m_kernel model' = m_kernel model;
  dp_rdr : m_channel_reader model' = m_channel_reader model }.

Definition dest_mem (addr n : word) (FULL FULL' : word -> option byte) : Prop :=
  (forall x : word, bv_unsigned x < bv_unsigned addr \/ bv_unsigned addr + bv_unsigned n <= bv_unsigned x -> FULL' x = FULL x)
  /\ (forall x : word, bv_unsigned addr <= bv_unsigned x < bv_unsigned addr + bv_unsigned n -> FULL' x = None).

Record dest_hyps (E : env) (cs : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model)
       (m : amap) (addr n : word) (nZ : Z) (model' : Model) (FULL' : word -> option byte) : Prop := DH_ {
  dh_C : CSOK E cs R FULL model;
  dh_m : In m (a_maps cs);
  dh_nf : is_fog m = false;
  dh_Un : bv_unsigned n = nZ;
  dh_pos : 0 < nZ;
  dh_nal : nZ mod 4096 = 0;
  dh_al : bv_unsigned addr mod 4096 = 0;
  dh_in1 : bv_unsigned (edenot E (am_base m)) <= bv_unsigned addr;
  dh_in2 : bv_unsigned addr + nZ <= bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m));
  dh_post : dest_post addr n model model';
  dh_mem : dest_mem addr n FULL FULL' }.

Lemma tok_of_hole : forall k, mkind_eqb k KHOLE = true -> is_tok_kind k = true.
Proof. intros [] H; cbn in H |- *; congruence. Qed.

Lemma maps_match_tok_prefix : forall E hp ms l,
  (forall m0, In m0 hp -> is_fog m0 = true) -> maps_match E ms l -> maps_match E (hp ++ ms) l.
Proof.
  intros E hp ms l Hf HM. induction hp as [|h hp IH]; [exact HM|]. cbn [app maps_match].
  rewrite (Hf h (or_introl eq_refl)). left. apply IH. intros m0 Hm0. apply Hf. right. exact Hm0.
Qed.

Section Destroyed.
  Variables (E : env) (cs : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
  Variables (m : amap) (addr n : word) (nZ : Z) (model' : Model) (FULL' : word -> option byte).
  Hypothesis DH : dest_hyps E cs R FULL model m addr n nZ model' FULL'.
  Let HC := dh_C _ _ _ _ _ _ _ _ _ _ _ DH.
  Let Hm := dh_m _ _ _ _ _ _ _ _ _ _ _ DH.
  Let Hnf := dh_nf _ _ _ _ _ _ _ _ _ _ _ DH.
  Let Un := dh_Un _ _ _ _ _ _ _ _ _ _ _ DH.
  Let HnZpos := dh_pos _ _ _ _ _ _ _ _ _ _ _ DH.
  Let HnZal := dh_nal _ _ _ _ _ _ _ _ _ _ _ DH.
  Let Hal := dh_al _ _ _ _ _ _ _ _ _ _ _ DH.
  Let Hin1 := dh_in1 _ _ _ _ _ _ _ _ _ _ _ DH.
  Let Hin2 := dh_in2 _ _ _ _ _ _ _ _ _ _ _ DH.
  Let DPo := dh_post _ _ _ _ _ _ _ _ _ _ _ DH.
  Let DM := dh_mem _ _ _ _ _ _ _ _ _ _ _ DH.

  Let lo := bv_unsigned addr.
  Let hi := bv_unsigned addr + nZ.

  Lemma d_bounds : 0 < bv_unsigned (edenot E (am_len m)) /\ bv_unsigned (edenot E (am_base m)) mod 4096 = 0
                    /\ bv_unsigned (edenot E (am_len m)) mod 4096 = 0 /\ 0 < bv_unsigned (edenot E (am_base m))
                    /\ (bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m)) <= img_lo A
                        \/ img_hi A <= bv_unsigned (edenot E (am_base m)))
                    /\ bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m)) <= alloc_top (m_vmmaps model).
  Proof.
    pose proof (co_bounds _ _ _ _ _ _ _ _ _ _ _ _ HC) as B.
    exact (proj1 (Forall_forall _ _) B (amap_den E m) (maps_match_In E _ _ m (co_maps _ _ _ _ _ _ _ _ _ _ _ _ HC) Hm Hnf)).
  Qed.

  Lemma d_lohi : (hi <= img_lo A \/ img_hi A <= lo) /\ hi <= alloc_top (m_vmmaps model) /\ lo < hi /\ hi <= 2 ^ 64
                 /\ lo mod 4096 = 0 /\ hi mod 4096 = 0.
  Proof.
    pose proof d_bounds as (B1 & B2 & B3 & B0 & B4 & B5). pose proof (alloc_top_cs _ _ _ _ _ _ _ _ _ _ _ _ HC) as AT.
    subst lo hi. unfold CEIL, ATOPMAX in *.
    repeat split; try lia. rewrite Z.add_mod, Hal, HnZal by lia. reflexivity.
  Qed.
  Lemma d_atop : alloc_top (m_vmmaps model') = alloc_top (m_vmmaps model).
  Proof. apply alloc_top_isp. exact (dp_isp _ _ _ _ DPo). Qed.

  Lemma d_in_maps : forall x : word, lo <= bv_unsigned x < hi -> in_ivs (bv_unsigned x) (vm_maps (m_vmmaps model)) = true.
  Proof.
    intros x Hx. eapply in_ivs_maps_match; [exact (co_maps _ _ _ _ _ _ _ _ _ _ _ _ HC) | exact Hm | exact Hnf |]. subst lo hi. lia.
  Qed.

  Lemma d_wf' : model_ivs_wf model'.
  Proof.
    pose proof (co_wf _ _ _ _ _ _ _ _ _ _ _ _ HC) as (W1 & W2 & W3 & Wsp). pose proof d_lohi as (L1 & L2 & L3 & L4 & L5 & L6).
    unfold model_ivs_wf. rewrite (dp_maps _ _ _ _ DPo), (dp_noacc _ _ _ _ DPo), (dp_lazy _ _ _ _ DPo).
    split; [|split; [|split; [|unfold init_sp_ok in *; rewrite (dp_isp _ _ _ _ DPo); exact Wsp]]]; apply maps_subtract_wf; try assumption; rewrite Un; lia.
  Qed.

  Lemma d_sub_out : forall l (x : word), ivs_wf l -> bv_unsigned x < lo \/ hi <= bv_unsigned x ->
    in_ivs (bv_unsigned x) (maps_subtract l (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n)) = in_ivs (bv_unsigned x) l.
  Proof.
    intros l x W Hx. rewrite !in_ivs_covered. rewrite covered_maps_subtract by (try exact W; rewrite Un; lia). rewrite Un.
    replace (in_rng (bv_unsigned addr) (bv_unsigned addr + nZ) (bv_unsigned x)) with false
      by (symmetry; unfold in_rng; apply andb_false_iff; subst lo hi; destruct Hx; [left; apply Z.leb_gt | right; apply Z.ltb_ge]; lia).
    apply andb_true_r.
  Qed.

  Lemma d_sub_in : forall l (x : word), ivs_wf l -> lo <= bv_unsigned x < hi ->
    in_ivs (bv_unsigned x) (maps_subtract l (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n)) = false.
  Proof.
    intros l x W Hx. rewrite in_ivs_covered. rewrite covered_maps_subtract by (try exact W; rewrite Un; lia). rewrite Un.
    replace (in_rng (bv_unsigned addr) (bv_unsigned addr + nZ) (bv_unsigned x)) with true
      by (symmetry; unfold in_rng; apply andb_true_intro; subst lo hi; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    apply andb_false_r.
  Qed.

  Lemma d_maps_out : forall x : word, bv_unsigned x < lo \/ hi <= bv_unsigned x ->
    in_ivs (bv_unsigned x) (vm_maps (m_vmmaps model')) = in_ivs (bv_unsigned x) (vm_maps (m_vmmaps model)).
  Proof. intros x Hx. rewrite (dp_maps _ _ _ _ DPo). apply d_sub_out; [exact (proj1 (co_wf _ _ _ _ _ _ _ _ _ _ _ _ HC)) | exact Hx]. Qed.

  Lemma d_maps_in : forall x : word, lo <= bv_unsigned x < hi -> in_ivs (bv_unsigned x) (vm_maps (m_vmmaps model')) = false.
  Proof. intros x Hx. rewrite (dp_maps _ _ _ _ DPo). apply d_sub_in; [exact (proj1 (co_wf _ _ _ _ _ _ _ _ _ _ _ _ HC)) | exact Hx]. Qed.

  Lemma d_noacc_out : forall x : word, bv_unsigned x < lo \/ hi <= bv_unsigned x ->
    in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model')) = in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model)).
  Proof. intros x Hx. rewrite (dp_noacc _ _ _ _ DPo). apply d_sub_out; [exact (proj1 (proj2 (co_wf _ _ _ _ _ _ _ _ _ _ _ _ HC))) | exact Hx]. Qed.

  Lemma d_noacc_in : forall x : word, lo <= bv_unsigned x < hi -> in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model')) = false.
  Proof. intros x Hx. rewrite (dp_noacc _ _ _ _ DPo). apply d_sub_in; [exact (proj1 (proj2 (co_wf _ _ _ _ _ _ _ _ _ _ _ _ HC))) | exact Hx]. Qed.

  Lemma d_lazy_out : forall x : word, bv_unsigned x < lo \/ hi <= bv_unsigned x ->
    page_in_ranges (page_base x) (m_vm_lazy model') = page_in_ranges (page_base x) (m_vm_lazy model).
  Proof.
    intros x Hx. pose proof (co_wf _ _ _ _ _ _ _ _ _ _ _ _ HC) as (W1 & W2 & W3 & _). pose proof d_lohi as (L1 & L2 & L3 & L4 & L5 & L6).
    pose proof (page_of_byte_out_aligned x lo hi L5 L6 Hx) as P. subst lo hi.
    rewrite (dp_lazy _ _ _ _ DPo). apply page_in_ranges_subtract_out; [exact W3 | rewrite Un; lia | unfold page_size; rewrite Un; lia].
  Qed.

  Lemma d_vis_out : forall cs1 (x : word), a_vis cs1 = a_vis cs -> (bv_unsigned x < lo \/ hi <= bv_unsigned x) ->
    VIS E cs1 model' x = VIS E cs model x.
  Proof.
    intros cs1 x Hv Hx. unfold vis. rewrite d_atop, (d_maps_out x Hx), (d_noacc_out x Hx), (d_lazy_out x Hx), (in_allow_ext E cs cs1 Hv). reflexivity.
  Qed.

  Lemma d_vis_in : forall cs1 (x : word), lo <= bv_unsigned x < hi -> VIS E cs1 model' x = false.
  Proof.
    intros cs1 x Hx. pose proof d_lohi as (L1 & L2 & L3 & L4 & L5 & L6). unfold vis. rewrite d_atop, (d_maps_in x Hx). cbn [andb].
    replace (in_hull A (bv_unsigned x)) with false by (symmetry; unfold in_hull; apply andb_false_iff; destruct L1; [left; apply Z.leb_gt | right; apply Z.ltb_ge]; lia).
    replace (alloc_top (m_vmmaps model) <=? bv_unsigned x) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
  Qed.

  Lemma d_MR_out : forall cs1 (x : word), a_vis cs1 = a_vis cs -> (bv_unsigned x < lo \/ hi <= bv_unsigned x) ->
    MR E cs1 model' FULL' x = MR E cs model FULL x.
  Proof.
    intros cs1 x Hv Hx. unfold Mr, mrestrict, hid. rewrite (d_vis_out cs1 x Hv Hx). rewrite (proj1 DM x) by (subst lo hi; rewrite Un; exact Hx). reflexivity.
  Qed.

  Lemma d_MR_in : forall cs1 (x : word), lo <= bv_unsigned x < hi -> MR E cs1 model' FULL' x = None.
  Proof.
    intros cs1 x Hx. unfold Mr, mrestrict, hid. rewrite (d_vis_in cs1 x Hx). rewrite orb_true_r. reflexivity.
  Qed.

  Lemma d_eager : eager_used model' <= eager_used model.
  Proof.
    pose proof (co_wf _ _ _ _ _ _ _ _ _ _ _ _ HC) as Hwf. pose proof Hwf as (W1 & W2 & W3 & _). pose proof d_lohi as (L1 & L2 & L3 & L4 & L5 & L6).
    rewrite (eager_used_sem model' d_wf'), (eager_used_sem model Hwf). rewrite (dp_maps _ _ _ _ DPo).
    rewrite (proj1 (proj2 (maps_subtract_sem (vm_maps (m_vmmaps model)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n) W1 ltac:(rewrite Un; lia)))).
    apply sum_count_mono. intros x Hx. apply andb_prop in Hx as [Hx Hr]. apply negb_true_iff in Hx. apply negb_true_iff in Hr. apply negb_true_iff.
    rewrite (dp_noacc _ _ _ _ DPo), (dp_lazy _ _ _ _ DPo), !covered_app in Hx. rewrite covered_app.
    rewrite !covered_maps_subtract in Hx by (first [exact W2 | exact W3 | rewrite Un; lia]). rewrite Hr in Hx. cbn [negb] in Hx. rewrite !andb_true_r in Hx. exact Hx.
  Qed.

  Definition hole_prefix_ok (hp : list amap) : Prop :=
    hp = [] \/ exists ha hn, hp = [AM ha hn KHOLE] /\ bv_unsigned (edenot E ha) = bv_unsigned addr /\ bv_unsigned (edenot E hn) = nZ.

  Lemma dest_cs1_ok : forall sr' R' k' p nx pcs hp,
    regs_ok E sr' R' ->
    know_ok SEGS E (MR E cs model' FULL') k' ->
    map (amap_den E) pcs = iv_subtract (edenot E (am_base m)) (edenot E (am_len m)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n) ->
    Forall (fun pc => am_kind pc = am_kind m) pcs ->
    hole_prefix_ok hp ->
    CSOK E (ACS (mk_ss p sr' k' nx) (hp ++ replace_entry (a_maps cs) m pcs)
                (a_totsz cs) (a_ylo cs) (a_eager cs)
                (a_vis cs) (a_ghost cs) (a_abytes cs) (a_brk cs) (a_fd cs) (a_tidset cs)) R' FULL' model'.
  Proof.
    intros sr' R' k' p nx pcs hp Hregs Hknow Hpcs Hkinds Hhp.

    assert (HPnone : Forall (fun m0 => am_kind m0 = KNONE \/ am_kind m0 = KNONELAZY -> False) hp).
    { destruct Hhp as [-> | (ha & hn & -> & _ & _)]; [constructor|]. constructor; [|constructor]. cbn. intros [X|X]; discriminate. }
    assert (HPlazy : Forall (fun m0 => am_kind m0 = KRWLAZY -> False) hp).
    { destruct Hhp as [-> | (ha & hn & -> & _ & _)]; [constructor|]. constructor; [|constructor]. cbn. intros X; discriminate. }
    assert (HPfog : forall m0, In m0 hp -> is_fog m0 = true).
    { intros m0 Hm0. destruct Hhp as [-> | (ha & hn & -> & _ & _)]; [destruct Hm0|]. destruct Hm0 as [<-|[]]. reflexivity. }
    pose proof (co_wf _ _ _ _ _ _ _ _ _ _ _ _ HC) as Hwf. pose proof Hwf as (W1 & W2 & W3 & _).
    pose proof d_lohi as (L1 & L2 & L3 & L4 & L5 & L6). pose proof d_bounds as (B1 & B2 & B3 & B0 & B4 & B5).
    pose proof d_wf' as Hwf'. pose proof d_eager as EG. pose proof d_atop as ATOP.
    pose proof (alloc_top_cs _ _ _ _ _ _ _ _ _ _ _ _ HC) as AT. unfold CEIL, ATOPMAX in AT.
    pose proof (co_seps _ _ _ _ _ _ _ _ _ _ _ _ HC) as SEPS. pose proof (co_maps _ _ _ _ _ _ _ _ _ _ _ _ HC) as MM.
    assert (DISJ := fun m' Hm' Hnf' Hne => maps_match_disjoint E (a_maps cs) _ m m' MM SEPS Hm Hm' Hnf Hnf' Hne).
    assert (DISJ' : forall m', In m' (a_maps cs) -> is_fog m' = false -> m <> m' ->
              bv_unsigned (edenot E (am_base m')) + bv_unsigned (edenot E (am_len m')) <= lo
              \/ hi <= bv_unsigned (edenot E (am_base m'))).
    { intros m' Hm' Hnf' Hne. pose proof (DISJ m' Hm' Hnf' Hne) as D. unfold iv_disjoint, amap_den in D. cbn [fst snd] in D. unfold lo, hi. lia. }
    assert (KNF : forall m', am_kind m' = KNONE \/ am_kind m' = KNONELAZY \/ am_kind m' = KRWLAZY -> is_fog m' = false).
    { intros m' Hk. unfold is_fog. destruct Hk as [-> |[-> | ->]]; reflexivity. }
    assert (BND : forall m', In m' (a_maps cs) -> is_fog m' = false -> 0 < bv_unsigned (edenot E (am_len m'))).
    { intros m' Hm' Hnf'. pose proof (proj1 (Forall_forall _ _) (co_bounds _ _ _ _ _ _ _ _ _ _ _ _ HC) (amap_den E m')
                    (maps_match_In E _ _ m' MM Hm' Hnf')) as (Bm1 & _). exact Bm1. }
    assert (BNDl : forall iv, In iv (vm_maps (m_vmmaps model)) -> 0 < bv_unsigned (snd iv)).
    { intros iv Hiv. exact (proj1 (proj1 (Forall_forall _ _) (co_bounds _ _ _ _ _ _ _ _ _ _ _ _ HC) iv Hiv)). }

    assert (PCS : forall pc, In pc pcs ->
              bv_unsigned (edenot E (am_base m)) <= bv_unsigned (edenot E (am_base pc))
              /\ bv_unsigned (edenot E (am_base pc)) + bv_unsigned (edenot E (am_len pc)) <= bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m))
              /\ (bv_unsigned (edenot E (am_base pc)) + bv_unsigned (edenot E (am_len pc)) <= lo \/ hi <= bv_unsigned (edenot E (am_base pc)))
              /\ In (amap_den E pc) (iv_subtract (edenot E (am_base m)) (edenot E (am_len m)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n))).
    { intros pc Hpc. pose proof (in_map (amap_den E) _ _ Hpc) as Hin. rewrite Hpcs in Hin.
      assert (Hwfm : iv_wf (edenot E (am_base m), edenot E (am_len m))) by (unfold iv_wf, B, S; cbn [fst snd]; lia).
      pose proof (iv_subtract_pieces _ _ _ _ _ Hwfm Hin) as (P1 & P2 & P3).
      unfold amap_den in P1, P2, P3. cbn [fst snd] in P1, P2, P3. rewrite Un in P3. subst lo hi. auto. }
    match goal with |- CSOK _ ?c _ _ _ => set (cs1 := c) end.
    assert (HIDOUT : forall x : word, bv_unsigned x < lo \/ hi <= bv_unsigned x -> HID E cs1 model' x = HID E cs model x).
    { intros x Hx. unfold hid. rewrite (d_vis_out cs1 x eq_refl Hx). reflexivity. }
    assert (HALLOW : ALLOW E cs1 = ALLOW E cs) by reflexivity.
    destruct HC as [Xregs Xlog Xknow Xhalt Xfds Xfs Xtid Xres Xlimit Xmaps Xholes Xseps Xwf Xbounds Xlazyb Xnasub Xnone Xkinds Xtotsz Xsplit Xbrk Xsbrk Xeager Xabytes Xminv Xzero Xsinv Xisp Xargh Xlazyin Xnaal Xmres Xvdso Xrdr].
    constructor; rewrite ?HALLOW; unfold cs1; cbn [a_ss a_maps a_totsz a_ylo a_eager a_vis a_ghost a_abytes a_brk a_fd a_tidset kn s_regs s_log s_know s_next mk_ss]; fold cs1.
    - exact Hregs.
    - reflexivity.
    - unfold Mr. rewrite (hid_ext A argH E cs _ model') by reflexivity. exact Hknow.
    - rewrite (dp_halted _ _ _ _ DPo). exact Xhalt.
    - unfold fds_ok in *. rewrite (dp_fds _ _ _ _ DPo), (dp_fs _ _ _ _ DPo). exact Xfds.
    - rewrite (dp_fs _ _ _ _ DPo). exact Xfs.
    - rewrite (dp_tid _ _ _ _ DPo). exact Xtid.
    - rewrite (dp_res _ _ _ _ DPo). exact Xres.
    - rewrite (dp_limit _ _ _ _ DPo). exact Xlimit.
    -   rewrite (dp_maps _ _ _ _ DPo). rewrite Un. fold hi.
      apply maps_match_tok_prefix; [exact HPfog|].
      apply maps_match_subtract; [exact Xmaps | exact Xseps | exact BNDl | exact Hm | exact Hnf | lia | exact Hin1 | exact Hin2 | rewrite Hpcs, Un; reflexivity |].
      intros pc Hpc. rewrite <- Hnf. unfold is_fog. rewrite (proj1 (Forall_forall _ _) Hkinds pc Hpc). reflexivity.
    -   rewrite (dp_maps _ _ _ _ DPo), (dp_res _ _ _ _ DPo). rewrite Un. fold hi.
      assert (SUBL : forall iv, In iv (vm_reserved (m_vmmaps model) ++ maps_subtract (vm_maps (m_vmmaps model)) lo hi) ->
                exists r, In r (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model))
                          /\ bv_unsigned (fst r) <= bv_unsigned (fst iv)
                          /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= bv_unsigned (fst r) + bv_unsigned (snd r)
                          /\ (In r (vm_reserved (m_vmmaps model)) \/ (bv_unsigned (fst iv) + bv_unsigned (snd iv) <= lo \/ hi <= bv_unsigned (fst iv)))).
      { intros iv Hiv. apply in_app_iff in Hiv as [Hiv|Hiv].
        - exists iv. split; [apply in_app_iff; left; exact Hiv|]. split; [lia|]. split; [lia|]. left. exact Hiv.
        - destruct (maps_subtract_pieces _ _ _ iv W1 Hiv) as (r & Hr & R1 & R2 & R3).
          exists r. split; [apply in_app_iff; right; exact Hr|]. split; [exact R1|]. split; [exact R2|]. right. exact R3. }
      apply Forall_app. split.
      +   destruct Hhp as [-> | (ha & hn & -> & Hha & Hhn)]; [constructor|]. constructor; [|constructor].
        intros _. unfold uE. cbn [am_base am_len]. rewrite Hha, Hhn. split.
        * intros iv Hiv. destruct (SUBL iv Hiv) as (r & Hr & R1 & R2 & R3). destruct R3 as [Hres|Hout]; [|subst lo hi; lia].

          (* the reserved list now also holds the launch's ranges; map m is clear of every
             reserved range (co_mres) and the hole lies inside m *)
          pose proof (proj1 (Forall_forall _ _) Xmres (amap_den E m) (maps_match_In E _ _ m Xmaps Hm Hnf)) as HD.
          pose proof (proj1 (Forall_forall _ _) HD r Hres) as D.
          unfold iv_disjoint, amap_den in D. cbn [fst snd] in D. subst lo hi. lia.
        *
          destruct Xsplit as (Y & HY1 & HY2 & HY3 & HY4).
          destruct (HY4 (fst (amap_den E m)) (snd (amap_den E m)) ltac:(apply in_app_iff; right; exact (maps_match_In E _ _ m Xmaps Hm Hnf))) as [Hlow|Hhigh];
            unfold amap_den in *; cbn [fst snd] in *; rewrite ?KHI_eq in *; [left; lia | right; lia].
      +
        apply Forall_forall. intros m' Hm' Hk'.
        destruct (in_replace_entry _ _ _ _ Hm') as [[Hin Hne]|[_ Hpc]].
        * destruct (proj1 (Forall_forall _ _) Xholes m' Hin Hk') as [F1 F2]. split; [|exact F2].
          intros iv Hiv. destruct (SUBL iv Hiv) as (r & Hr & R1 & R2 & _). destruct (F1 r Hr); lia.
        * exfalso. pose proof (proj1 (Forall_forall _ _) Hkinds m' Hpc) as Hk. unfold is_hole in Hk'. cbn beta in Hk. rewrite Hk in Hk'.
          pose proof Hnf as Hnf0. unfold is_fog in Hnf0. rewrite (tok_of_hole _ Hk') in Hnf0. discriminate.
    -   rewrite (dp_maps _ _ _ _ DPo). apply seps_maps_subtract; [exact Xseps | exact W1 | rewrite Un; lia].
    - exact Hwf'.
    -   rewrite (dp_maps _ _ _ _ DPo), ATOP. rewrite Un. fold hi. apply maps_subtract_bounds; [exact L5 | exact L6 | lia | exact Xbounds].
    -   rewrite (dp_lazy _ _ _ _ DPo), ATOP. apply Forall_forall. intros q Hq.
      destruct (maps_subtract_pieces _ _ _ q W3 Hq) as (r & Hr & R1 & R2 & _).
      pose proof (proj1 (Forall_forall _ _) Xlazyb r Hr) as [Y1 Y2]. split; lia.
    -   intros z Hz. rewrite (dp_maps _ _ _ _ DPo). rewrite (dp_noacc _ _ _ _ DPo) in Hz.
      rewrite in_ivs_covered in Hz |- *. rewrite covered_maps_subtract in Hz |- * by (first [exact W1 | exact W2 | rewrite Un; lia]).
      apply andb_prop in Hz as [Hz Hr]. rewrite <- in_ivs_covered in Hz |- *. rewrite (Xnasub z Hz), Hr. reflexivity.
    -   apply Forall_forall. intros m' Hm' Hk'. rewrite (dp_noacc _ _ _ _ DPo).
      apply in_app_iff in Hm' as [Hhp1|Hm']; [exfalso; exact (proj1 (Forall_forall _ _) HPnone m' Hhp1 Hk')|].
      destruct (in_replace_entry _ _ _ _ Hm') as [[Hin Hne]|[_ Hpc]].
      + pose proof (proj1 (Forall_forall _ _) Xnone m' Hin Hk') as X.
        assert (Hnf' : is_fog m' = false) by (apply KNF; tauto).
        unfold amap_den in *. apply maps_subtract_keeps; [rewrite Un; lia | exact (BND m' Hin Hnf') | exact X |].
        cbn [fst snd]. rewrite Un. pose proof (DISJ' m' Hin Hnf' ltac:(congruence)). unfold lo, hi in *. lia.
      + pose proof (proj1 (Forall_forall _ _) Hkinds m' Hpc) as Hk. rewrite Hk in Hk'.
        pose proof (proj1 (Forall_forall _ _) Xnone m Hm Hk') as X.
        destruct (PCS m' Hpc) as (_ & _ & _ & P4). eapply maps_subtract_in_pieces; [exact X | exact P4].
    -   apply Forall_forall. intros m' Hm' Hk' x Hx.
      apply in_app_iff in Hm' as [Hhp1|Hm']; [exfalso; exact (proj1 (Forall_forall _ _) HPlazy m' Hhp1 Hk')|].
      destruct (in_replace_entry _ _ _ _ Hm') as [[Hin Hne]|[_ Hpc]].
      + destruct (proj1 (Forall_forall _ _) Xkinds m' Hin Hk' x Hx) as [K1 K2].
        pose proof (DISJ' m' Hin ltac:(apply KNF; tauto) ltac:(congruence)) as D.
        rewrite d_noacc_out, d_lazy_out by lia. auto.
      + pose proof (proj1 (Forall_forall _ _) Hkinds m' Hpc) as Hk. rewrite Hk in Hk'.
        destruct (PCS m' Hpc) as (P1 & P2 & P3 & _).
        destruct (proj1 (Forall_forall _ _) Xkinds m Hm Hk' x ltac:(lia)) as [K1 K2].
        rewrite d_noacc_out, d_lazy_out by lia. auto.
    -   rewrite (dp_res _ _ _ _ DPo), (dp_maps _ _ _ _ DPo). rewrite sum_sizes_app in Xtotsz |- *.
      pose proof (sum_sizes_maps_subtract_le (vm_maps (m_vmmaps model)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n) W1 ltac:(rewrite Un; lia)). lia.
    -   destruct Xsplit as (Y & HY1 & HY2 & HY3 & HY4). exists Y. rewrite (dp_mbase _ _ _ _ DPo), (dp_res _ _ _ _ DPo), (dp_maps _ _ _ _ DPo).
      split; [exact HY1|]. split; [exact HY2|]. split; [exact HY3|].
      apply ledger_split_app_inv in HY4 as [S1 S2]. apply ledger_split_app; [exact S1 | apply ledger_split_maps_subtract; [exact W1 | exact S2]].
    - rewrite (dp_brk _ _ _ _ DPo). exact Xbrk.
    - rewrite (dp_brk _ _ _ _ DPo), (dp_sbrk _ _ _ _ DPo). exact Xsbrk.
    -   lia.
    - exact Xabytes.
    -   destruct Xminv as [N1 N2 N3 N4 N5].
      assert (MAT : forall q, In q (m_vm_materialized model') -> In q (m_vm_materialized model) /\ (bv_unsigned q < lo \/ hi <= bv_unsigned q)).
      { intros q Hq. rewrite (dp_mat _ _ _ _ DPo) in Hq. apply filter_In in Hq as [Hq Ho]. split; [exact Hq|].
        unfold page_outside_range in Ho. apply negb_true_iff in Ho. apply andb_false_iff in Ho as [Ho|Ho];
          [apply Z.leb_gt in Ho | apply Z.ltb_ge in Ho]; unfold lo, hi; rewrite <- ?Un; lia. }
      constructor; rewrite ?(dp_limit _ _ _ _ DPo).
      + rewrite (dp_mat _ _ _ _ DPo). apply NoDup_filter. exact N1.
      + intros q Hq. apply N2. apply MAT. exact Hq.
      + intros q Hq. apply N3. apply MAT. exact Hq.
      + intros q Hq. destruct (MAT q Hq) as [Hq0 Hout]. pose proof (N4 q Hq0) as L0.
        rewrite <- (page_base_aligned' q (N2 q Hq0)). rewrite (d_lazy_out q Hout). rewrite page_base_aligned' by exact (N2 q Hq0). exact L0.
      + lia.
    -   intros x Hh Hmx Hna Hlz Hgh.
      destruct (Z_lt_le_dec (bv_unsigned x) lo) as [Hlt|Hge]; [|destruct (Z_lt_le_dec (bv_unsigned x) hi) as [Hlt2|Hge2]].
      + rewrite (proj1 DM x) by (unfold lo in *; lia). rewrite HIDOUT in Hh by lia. rewrite d_maps_out in Hmx by lia.
        rewrite d_noacc_out in Hna by lia. rewrite d_lazy_out in Hlz by lia. exact (Xzero x Hh Hmx Hna Hlz Hgh).
      + rewrite d_maps_in in Hmx by lia. discriminate.
      + rewrite (proj1 DM x) by (unfold hi in *; rewrite Un; lia). rewrite HIDOUT in Hh by lia. rewrite d_maps_out in Hmx by lia.
        rewrite d_noacc_out in Hna by lia. rewrite d_lazy_out in Hlz by lia. exact (Xzero x Hh Hmx Hna Hlz Hgh).
    -   eapply SINV_frame; [|exact Xsinv]. intros x Hx. apply (proj1 DM). pose proof (Xargh _ Hx). unfold hi in *. rewrite Un. lia.
    -   rewrite (dp_isp _ _ _ _ DPo). exact Xisp.
    -   rewrite ATOP. exact Xargh.
    -
      intros q Hq Hpos. rewrite (dp_lazy _ _ _ _ DPo) in Hq. rewrite (dp_maps _ _ _ _ DPo).
      destruct (maps_subtract_pieces _ _ _ q W3 Hq) as (r & Hr & R1 & R2 & R3).
      destruct (Xlazyin r Hr ltac:(lia)) as (e & He & E1 & E2).
      exact (maps_subtract_contains _ _ _ e (bv_unsigned (fst q)) (bv_unsigned (fst q) + bv_unsigned (snd q)) W1 He
               ltac:(lia) ltac:(lia) ltac:(lia) R3).
    -   rewrite (dp_noacc _ _ _ _ DPo). apply maps_subtract_aligned_pos; [exact W2 | exact Xnaal | exact L5 | rewrite Un; exact L6].
    - (* every piece left lies inside an old map, which was clear of every reserved
         range; the reserved list is unchanged *)
      rewrite (dp_maps _ _ _ _ DPo), (dp_res _ _ _ _ DPo).
      apply Forall_forall. intros q Hq.
      destruct (maps_subtract_pieces _ _ _ q W1 Hq) as (r & Hr & R1 & R2 & _).
      pose proof (proj1 (Forall_forall _ _) Xmres r Hr) as HD.
      apply Forall_forall. intros pr Hpr. pose proof (proj1 (Forall_forall _ _) HD pr Hpr) as D.
      unfold iv_disjoint in D |- *. lia.
    - (* co_vdso (as the grant's) *)
      rewrite (dp_res _ _ _ _ DPo), (dp_kernel _ _ _ _ DPo),
        (vdso_top_eq _ _ (dp_mbase _ _ _ _ DPo) (dp_isp _ _ _ _ DPo)).
      exact Xvdso.
    - (* co_rdr (the same) *)
      rewrite (dp_rdr _ _ _ _ DPo). exact Xrdr.
  Qed.
End Destroyed.

End Nodes.
