(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the run's CONFIG_RSEQ flag RZ added as a section variable and passed to x_stmt; the proofs are unchanged; taken in part from projects/simdjson/fuzz_ondemand/proofs/lib/AS/AsanPlanSoundSums.v, lines 608-619, 1584-1608, 1806. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanPlanSoundSums.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 74 of its 1689 lines of code are new or changed and 38 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/AS/AsanPlanSoundSums.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import
  PropExec CatExec CatSim SeqExec StoreOk ShapeAlg AgentLib
  AsanAcct AsanAcctShape SpinAlg Hoare.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AxSymExec3Sound AxSymRun3 AsanPlanCore AsanPlan AsanPlanSound.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanPopFree.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require AsanHeapSortDef AsanHeapSort.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AsanPlanSoundSums () := KReplay.lz_vm "#$oWC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2ASAAsanPlanSoundSums4APSX=istrncpy_spec!tBr8!tB'2AP:x_!t9'!t4~8x_sealedI!t2}3acs00!t/r:AxSymExec33AX23env00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I!ut:?!s<25State5Model00C9!xgqShapeAlg4TSet!xcr=!}J03APS5cs_ok!v<45Logic2eq!vV>4bool00C!tq~!tq$6alwaysK!tVA1!~C~@summary!#3W'K!ybC1!vn83and!yGt9!~#$Run39env!sP%!v&~3nxtC!|7J2Fs2FsC!|eP4m_fsI!vAq7SpinAlg9srealizes00C!x1;3app!~hK<MemImageType7Segment!{y~!{y+cfg_of!xU~2pc!u<~!u<%7co_know!t7r?!#:x+!t9$4AX2S7know_ok!uK~!uK%2Mr!w]~2knC!#3`66eq_ind!tH~D!#5Z2_re!z?~PC!t>4eqC56Stdlib6ZArith6BinInt1Z3eqbK!#:`:1!~I<4negb!#7rC2I!#@x<Z!~Kt!uz/7ret_lit!t1~7reg_lit!u|<3nat!#Bc-!sE7!w$>andb!#DX=Z!v|/!sb3prod!#Fv~3AX24expr!x3t!t329spli!x8~!x8$3reg!u=~AX23xhi!wt=list!wt~!wt$6kentry!}'~AP;off_image_xK!z:~!z:'!#F7~8kimg_cut!#68;6modulo!yO~AX25two64!#7d<ltb!sC=add!s`>e!#3d@!v{~P;kwritable_x!#7H~!x1$ov!wi~AX2>ranges_apart!uF~AP:after_callK!#3S@2K!#3S~!#3S'1!t5~AX25sadd!~E~2AP8SEALED_W!vO~!vO-2!#4`~kn_havoc!#4`<eqb_eq!#?Y;9andb_prop!#GP78!#GP$_rK!#?^@1!tO<2l!#6M=ltb_!sF>2le!sb>eb_leC;!v{p!#e]95!s5$=!#E7%_sound!#]`rPropExec4getrC!#`0?7Z_to_bv!tQr5Hoare6ret_ok!vw~!vw4?w_!#H#%!vy&4!xc&9micromega;ZifyClasses;rew_iff_rev!zt3Peano2lt!siB9and_morph!sOB5mkrelI!#IG?0!zc=of_na!{G44Znat5Nat2Z6inj!{i?>pow_pos_nonneg!#=r<pow!#_+74True!tq>:pow!t'&!#9WA1I!vI5:ZM!vT,!t#$!yA$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Hr<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op205K!uOA1!v6<8B!t\&C!x_@CZ!sT$Checker!}p<!sX-=!sX0C!xs<4find!#4/~!#4/2;!#4/$!u9%!#>T~26edeno!#R8r!#`S79xhi!w\'!#9D>;bv_unsigne!w;~!w;5Aw_!#U@'_!v4~!v416estart!u_~!u_48k0!wN%!#S#~!#S#&2!#8T75False00K!#8q<1!#D/79!s_$_indI!#{4?5Instr5aluop00!u_~!u_+3!t3~!t3+4!ulHmul!ul~!ul05!t3~!t3+6!t3~!t3+7!t3~!t3+8!#3Yq!~F:A!#X',!#9<w!#4y75elenZ!#y#J>!zp$!sE+8store!#rBt!tx8D!#X~0!vA%!$%{8or!#x`~!#x`%9!vX$!#l8$!#B&F3!#BtD7!#:[~!#:['u_lit!$/ksAgentLib7u64!v3:!#Hm+2!#FoE8!vNE!vqF2!#U3~!#U33!#ao%!#Ah&!#X[6!#Q&$fl!#PBDappK!#G1?!#MD/2!zDD5Psatz06!sOK2!tLN1!x]@3!|0I1!thK4!xf>3Pol!$:F>1Z!t]8!z<36!$6]9x00!$/Qq6CatSim6msteps!$:<t!#[Z'mkst!t'r!{t5>asanreflect_fx!uC{7seg_rom!t-r7CatExec6wbytes!#>7~!#>7+<!#gr%BYTES!tA~!tA-7kept_okK!$BcC1!#O^@4BvWf!#`u~!#`u3call_node!#`uG6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#ix;6length!v#~!v#4C!yL/_!tN&!tn+5Lists7ListDef3nth!#?A~!#?A&:!|E%_nthK!tY:6Forall!#o8s!#Wd8!#pM$!{O$!#7t53and!$C~4!#f|%e!#Dqs!tq84flat!#5|z3rdn!#\y~X26a!#Yk$!#J^X@word_to_le_!#6o$!#i[Be!sH>9i!#iX'!~sBeq_iff!|<;6firstn!|[<map!sB<seq!#7h~!#7h+:rdn_of_!~8u!#:D:rdn1_overlay!w#B7!#pk%!#5f~!#5f2>!#}$&!y`&!#:U?C!#uS%_!#c=-!ve~!ve,9!|?%_SA!}O~!}O$_base!t3~AX25a_off!#th<to!#th6!#sv+max!#<e>@!#uP$_!sm%!$D|>8max_spec!#IPE3C3!y1%7tactics<f_equal_help!#=Y~!#=Y@nth_hi!#{y~!#{y5!$Mz%!$+/%!#>a~!#>a1ou!#|MB8or!#|L%!$VYrtoreOk<!tX&grow!$]AB2!#\<~d3APS:node1_stm!v6,!#9R$4List2In!u}r?AsanHeapSortDef7HS_DST!#KGr!$30-<caller_savedK!#`H:2!s@<1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope Z_scope.

Module APSX.
Import AX2. Import AX2S. Import AP. Import APS.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition kept_ok (regs regs' : bvmap 5 word) : Prop :=
  forall r : bv 5, r <> 0%bv -> ~ In (ridx r) caller_saved -> getr regs' r = getr regs r.

Section Specs.
Variable SEGS : list Segment.

Definition fill_spec (entry cmax : Z) : Prop :=
  forall mem0 (s c : word) (n : Z) (regs : bvmap 5 word) (ret : word),
    0 <= n -> bv_unsigned s + n < 2 ^ 64 ->
    store_ok SEGS mem0 s (Z.to_nat n) = true ->
    bv_unsigned c < cmax ->
    ret_ok ret -> getr regs 1%bv = ret ->
    getr regs 10%bv = s -> getr regs 11%bv = c -> getr regs 12%bv = Z_to_bv 64 n ->
    exists regs',
      msteps SEGS (mkst regs (Z_to_bv 64 entry) mem0 (seg_rom SEGS))
                  (mkst regs' ret (wbytes mem0 s (repeat (Z_to_bv 8 (bv_unsigned c)) (Z.to_nat n))) (seg_rom SEGS))
      /\ kept_ok regs regs' /\ getr regs' 10%bv = s.

Definition copy_spec (entry : Z) : Prop :=
  forall mem0 (dst src : word) (n : Z) (bs : list byte) (regs : bvmap 5 word) (ret : word),
    0 <= n -> length bs = Z.to_nat n ->
    rdn SEGS mem0 src (length bs) = Some bs ->
    store_ok SEGS mem0 dst (length bs) = true ->
    (bv_unsigned dst + n <= bv_unsigned src \/ bv_unsigned src + n <= bv_unsigned dst) ->
    bv_unsigned src + n < 2 ^ 64 -> bv_unsigned dst + n < 2 ^ 64 ->
    ret_ok ret -> getr regs 1%bv = ret ->
    getr regs 10%bv = dst -> getr regs 11%bv = src -> getr regs 12%bv = Z_to_bv 64 n ->
    exists regs',
      msteps SEGS (mkst regs (Z_to_bv 64 entry) mem0 (seg_rom SEGS))
                  (mkst regs' ret (wbytes mem0 dst bs) (seg_rom SEGS))
      /\ kept_ok regs regs' /\ getr regs' 10%bv = dst.

Definition miz_spec (entry : Z) : Prop :=
  forall mem (beg sp : word) (N : Z) (regs : bvmap 5 word) (ret : word),
    0 <= N <= 2 ^ 40 -> bv_unsigned beg + N + 8 <= 2 ^ 64 -> 16 <= bv_unsigned sp ->
    store_ok SEGS mem (Z_to_bv 64 (bv_unsigned sp - 8)) 8 = true ->
    (bv_unsigned beg + N <= bv_unsigned sp - 8 \/ bv_unsigned sp <= bv_unsigned beg) ->
    (forall a : word, bv_unsigned beg <= bv_unsigned a < bv_unsigned beg + N ->
       rdn SEGS mem a 1 = Some [Z_to_bv 8 0]) ->
    ret_ok ret -> getr regs 1%bv = ret -> getr regs 2%bv = sp ->
    getr regs 10%bv = beg -> getr regs 11%bv = Z_to_bv 64 N ->
    exists regs',
      msteps SEGS (mkst regs (Z_to_bv 64 entry) mem (seg_rom SEGS))
                  (mkst regs' ret (wbytes mem (Z_to_bv 64 (bv_unsigned sp - 8)) (word_to_le_bytes 8 ret)) (seg_rom SEGS))
      /\ kept_ok regs regs' /\ getr regs' 10%bv = Z_to_bv 64 1.

Definition SEALED_BYTES : list byte :=
  [Z_to_bv 8 0x3c; Z_to_bv 8 0x73; Z_to_bv 8 0x65; Z_to_bv 8 0x61; Z_to_bv 8 0x6c; Z_to_bv 8 0x65; Z_to_bv 8 0x64; Z_to_bv 8 0x3e]
  ++ repeat (Z_to_bv 8 0) 4087.

Definition istrncpy_spec (entry src : Z) : Prop :=
  forall mem0 (dst : word) (regs : bvmap 5 word) (ret : word),
    (forall i, src <= i < src + 9 -> mem0 (Z_to_bv 64 i) = None) ->
    store_ok SEGS mem0 dst 4095%nat = true ->
    bv_unsigned dst + 4095 < 2 ^ 64 ->
    (bv_unsigned dst + 4095 <= src \/ src + 9 <= bv_unsigned dst) ->
    ret_ok ret -> getr regs 1%bv = ret ->
    getr regs 10%bv = dst -> getr regs 11%bv = Z_to_bv 64 src -> getr regs 12%bv = Z_to_bv 64 4095 ->
    exists regs',
      msteps SEGS (mkst regs (Z_to_bv 64 entry) mem0 (seg_rom SEGS))
                  (mkst regs' ret (wbytes mem0 dst SEALED_BYTES) (seg_rom SEGS))
      /\ kept_ok regs regs' /\ getr regs' 10%bv = dst.

End Specs.

Lemma reg_of_ridx : forall (r : bv 5) n, ridx r = n -> r = Z_to_bv 5 (Z.of_nat n).
Proof.
  intros r n H. unfold ridx in H. apply bv_eq. rewrite Z_to_bv_unsigned.
  pose proof (bv_unsigned_in_range _ r) as Hr. change (bv_modulus 5) with 32%Z in Hr.
  unfold bv_wrap. change (bv_modulus 5) with 32%Z. rewrite Z.mod_small by lia. lia.
Qed.

Lemma regs_ok_pointwise : forall E sr R,
  (forall r : bv 5, r <> 0%bv -> getr R r = edenot E (nth (ridx r) sr (ELit 0))) -> regs_ok E sr R.
Proof.
  intros E sr R H r. unfold sr_get. destruct (bv_eqb r 0) eqn:Hr0.
  - assert (r = 0%bv) by (apply bv_eq; unfold bv_eqb in Hr0; apply Z.eqb_eq in Hr0; exact Hr0). subst r.
    cbn [edenot]. apply getr_zero.
  - apply H. intros X. subst r. unfold bv_eqb in Hr0. rewrite Z.eqb_refl in Hr0. discriminate.
Qed.

Lemma caller_saved_nodup : List.NoDup caller_saved.
Proof.
  unfold caller_saved.
  repeat (apply List.NoDup_cons; [cbn; intros H; repeat (destruct H as [H|H]; [lia|]); exact H|]). apply List.NoDup_nil.
Qed.

Lemma nth_sr_fresh_out : forall cs0 nx sr i,
  ~ In i cs0 -> nth i (sr_fresh sr cs0 nx) (ELit 0) = nth i sr (ELit 0).
Proof.
  intros cs0. induction cs0 as [|c t IH]; intros nx sr i Hn; cbn [sr_fresh]; [reflexivity|].
  rewrite IH by (intros X; apply Hn; right; exact X). rewrite nth_sr_upd.
  destruct (Nat.eqb_spec i c) as [->|]; [exfalso; apply Hn; left; reflexivity | reflexivity].
Qed.

Lemma nth_sr_fresh_in : forall cs0 nx sr j,
  List.NoDup cs0 -> (j < length cs0)%nat -> nth (nth j cs0 0%nat) (sr_fresh sr cs0 nx) (ELit 0) = EVar (nx + j).
Proof.
  intros cs0. induction cs0 as [|c t IH]; intros nx sr j Hnd Hj; cbn [length] in Hj; [lia|].
  inversion Hnd as [|c' t' Hnotin Hnd']; subst.
  cbn [sr_fresh]. destruct j as [|j].
  - cbn [nth]. rewrite nth_sr_fresh_out by exact Hnotin. rewrite nth_sr_upd, Nat.eqb_refl. f_equal. lia.
  - cbn [nth]. rewrite IH by (assumption || lia). f_equal. lia.
Qed.

Definition ext_call (E : env) (nx : nat) (R' : bvmap 5 word) : env :=
  Env (fun n => if (Nat.leb nx n && Nat.ltb n (nx + NCS))%bool
                then getr R' (Z_to_bv 5 (Z.of_nat (nth (n - nx) caller_saved 0%nat)))
                else ev E n) (eb E).

Lemma ext_call_agree : forall E nx R', env_agree nx E (ext_call E nx R').
Proof.
  intros E nx R'. split; [|reflexivity]. intros n Hn. cbn [ext_call ev].
  destruct (Nat.leb_spec nx n); [lia|]. reflexivity.
Qed.

Lemma ext_call_var : forall E nx R' j, (j < NCS)%nat ->
  ev (ext_call E nx R') (nx + j) = getr R' (Z_to_bv 5 (Z.of_nat (nth j caller_saved 0%nat))).
Proof.
  intros E nx R' j Hj. cbn [ext_call ev].
  replace (Nat.leb nx (nx + j) && Nat.ltb (nx + j) (nx + NCS))%bool with true.
  2:{ symmetry. apply andb_true_intro. split; [apply Nat.leb_le; lia | apply Nat.ltb_lt; lia]. }
  f_equal. f_equal. f_equal. f_equal. lia.
Qed.

Lemma nth_sr_vars_lt' : forall b sr r, AP.sr_vars_lt b sr = true -> (r < 32)%nat -> AP.expr_vars_lt b (nth r sr (ELit 0)) = true.
Proof.
  intros b sr. induction sr as [|x t IH]; intros r H Hr; [destruct r; reflexivity|].
  cbn [AP.sr_vars_lt] in H. apply andb_prop in H as [H1 H2]. destruct r as [|r]; [exact H1|]. cbn [nth]. apply IH; [exact H2 | lia].
Qed.

Lemma regs_after_call : forall E sr R R' nx rv,
  regs_ok E sr R -> AP.sr_vars_lt nx sr = true -> kept_ok R R' ->
  match rv with Some e => AP.expr_vars_lt nx e = true /\ getr R' (Z_to_bv 5 10) = edenot E e | None => True end ->
  regs_ok (ext_call E nx R')
          (match rv with Some e => sr_upd (sr_fresh sr caller_saved nx) 10 e | None => sr_fresh sr caller_saved nx end) R'.
Proof.
  intros E sr R R' nx rv HR Hsv Hkept Hrv.
  pose proof (ext_call_agree E nx R') as Hag.
  assert (OLD : forall i, (i < 32)%nat -> edenot (ext_call E nx R') (nth i sr (ELit 0)) = edenot E (nth i sr (ELit 0))).
  { intros i Hi. symmetry. apply (edenot_agree' nx); [exact Hag|]. apply nth_sr_vars_lt'; assumption. }
  apply regs_ok_pointwise. intros r Hr0.
  assert (CASES : forall i, (i < 32)%nat -> In i caller_saved \/ ~ In i caller_saved).
  { intros i _. destruct (in_dec Nat.eq_dec i caller_saved); auto. }
  pose proof (ridx_range r) as Hrr.
  assert (GEN : getr R' r = edenot (ext_call E nx R') (nth (ridx r) (sr_fresh sr caller_saved nx) (ELit 0))).
  { destruct (CASES (ridx r) Hrr) as [Hin|Hnin].
    - destruct (In_nth caller_saved (ridx r) 0%nat Hin) as (j & Hj & Hnth).
      rewrite <- Hnth at 1. rewrite nth_sr_fresh_in by (apply caller_saved_nodup || exact Hj).
      cbn [edenot]. rewrite ext_call_var by exact Hj. rewrite Hnth. rewrite <- (reg_of_ridx r _ eq_refl). reflexivity.
    - rewrite nth_sr_fresh_out by exact Hnin. rewrite OLD by exact Hrr.
      rewrite (Hkept r Hr0 Hnin). pose proof (HR r) as X. unfold sr_get in X.
      destruct (bv_eqb r 0) eqn:Hb; [exfalso; apply Hr0; apply bv_eq; unfold bv_eqb in Hb; apply Z.eqb_eq in Hb; exact Hb|].
      exact X. }
  destruct rv as [e|]; [|exact GEN].
  destruct Hrv as [Hev Ha0]. rewrite nth_sr_upd.
  destruct (Nat.eqb_spec (ridx r) 10) as [H10|H10]; [|exact GEN].
  rewrite (reg_of_ridx r 10 H10). change (Z.of_nat 10) with 10%Z.
  rewrite Ha0. apply (edenot_agree' nx); [exact Hag | exact Hev].
Qed.

Lemma wbytes_same : forall bs m (a : word),
  bv_unsigned a + Z.of_nat (length bs) <= 2 ^ 64 ->
  (forall j, (j < length bs)%nat -> m (Z_to_bv 64 (bv_unsigned a + Z.of_nat j)) = Some (nth j bs (Z_to_bv 8 0))) ->
  wbytes m a bs = m.
Proof.
  intros bs m a Hnw Hall. apply functional_extensionality. intros x.
  pose proof (u64_range x) as Hx.
  destruct (Z_lt_dec (bv_unsigned x) (bv_unsigned a)) as [Hlt|Hge].
  { apply wbytes_out; [exact Hnw | lia]. }
  destruct (Z_lt_dec (bv_unsigned x) (bv_unsigned a + Z.of_nat (length bs))) as [Hin|Hout].
  2: { apply wbytes_out; [exact Hnw | lia]. }
  set (j := Z.to_nat (bv_unsigned x - bv_unsigned a)).
  assert (Hxj : x = Z_to_bv 64 (bv_unsigned a + Z.of_nat j)).
  { subst j. rewrite Z2Nat.id by lia. replace (bv_unsigned a + (bv_unsigned x - bv_unsigned a)) with (bv_unsigned x) by lia.
    symmetry. apply Z_to_bv_bv_unsigned. }
  rewrite Hxj at 1. rewrite wbytes_nth by lia. rewrite Hxj. symmetry. apply Hall. lia.
Qed.

Lemma wbytes_defined : forall bs m (a : word) j,
  bv_unsigned a + Z.of_nat (length bs) <= 2 ^ 64 -> (j < length bs)%nat ->
  wbytes m a bs (Z_to_bv 64 (bv_unsigned a + Z.of_nat j)) <> None.
Proof. intros bs m a j Hnw Hj. rewrite wbytes_nth by assumption. discriminate. Qed.

Lemma rdn_overlay_all : forall segs m n (a : word) b,
  bv_unsigned a + Z.of_nat n <= 2 ^ 64 ->
  (forall i, 0 <= i < Z.of_nat n -> m (Z_to_bv 64 (bv_unsigned a + i)) = Some b) ->
  rdn segs m a n = Some (repeat b n).
Proof.
  intros segs m n; induction n as [|n IH]; intros a b Hnw Hall; [reflexivity|].
  cbn [rdn repeat].
  pose proof (Hall 0 ltac:(lia)) as H0. rewrite Z.add_0_r, Z_to_bv_bv_unsigned in H0. rewrite H0.
  destruct n as [|n'].
  - reflexivity.
  - assert (Hu1 : bv_unsigned (a + 1)%bv = bv_unsigned a + 1) by (apply u_add1; lia).
    rewrite (IH (a + 1)%bv b); [reflexivity | rewrite Hu1; lia |].
    intros i Hi. rewrite Hu1. replace (bv_unsigned a + 1 + i) with (bv_unsigned a + (1 + i)) by lia. apply Hall. lia.
Qed.

Lemma rdn1_overlay : forall segs m (a : word) b, m a = Some b -> rdn segs m a 1 = Some [b].
Proof. intros segs m a b H. cbn [rdn]. rewrite H. reflexivity. Qed.

Lemma rdn_nth : forall segs m n (a : word) bs j,
  bv_unsigned a + Z.of_nat n <= 2 ^ 64 ->
  rdn segs m a n = Some bs -> (j < n)%nat ->
  rdn segs m (Z_to_bv 64 (bv_unsigned a + Z.of_nat j)) 1 = Some [nth j bs (Z_to_bv 8 0)].
Proof.
  intros segs m n; induction n as [|n IH]; intros a bs j Hnw H Hj; [lia|].
  cbn [rdn] in H.
  destruct (match m a with Some b0 => Some b0 | None => seg_rom segs a end) as [b0|] eqn:Hb0; [|discriminate].
  destruct (rdn segs m (a + 1)%bv n) as [rest|] eqn:Hrest; [|discriminate]. injection H as <-.
  destruct j as [|j'].
  - cbn [nth]. rewrite Z.add_0_r, Z_to_bv_bv_unsigned. cbn [rdn]. rewrite Hb0. reflexivity.
  - cbn [nth]. destruct n as [|n'']; [lia|].
    assert (Hu1 : bv_unsigned (a + 1)%bv = bv_unsigned a + 1) by (apply u_add1; lia).
    replace (bv_unsigned a + Z.of_nat (S j')) with (bv_unsigned (a + 1)%bv + Z.of_nat j') by lia.
    apply (IH (a + 1)%bv rest j'); [lia | exact Hrest | lia].
Qed.

Lemma rdn_of_nth : forall segs m n (a : word) (f : nat -> byte),
  bv_unsigned a + Z.of_nat n <= 2 ^ 64 ->
  (forall j, (j < n)%nat -> rdn segs m (Z_to_bv 64 (bv_unsigned a + Z.of_nat j)) 1 = Some [f j]) ->
  rdn segs m a n = Some (map f (seq 0 n)).
Proof.
  intros segs m n; induction n as [|n IH]; intros a f Hnw Hall; [reflexivity|].
  cbn [rdn seq map].
  pose proof (Hall 0%nat ltac:(lia)) as H0. rewrite Z.add_0_r, Z_to_bv_bv_unsigned in H0. cbn [rdn] in H0.
  destruct (match m a with Some b0 => Some b0 | None => seg_rom segs a end) as [b0|]; [|discriminate].
  injection H0 as ->.
  destruct n as [|n'].
  - reflexivity.
  - assert (Hu1 : bv_unsigned (a + 1)%bv = bv_unsigned a + 1) by (apply u_add1; lia).
    rewrite (IH (a + 1)%bv (fun j => f (S j))); [rewrite <- seq_shift, map_map; reflexivity | lia |].
    intros j Hj. rewrite Hu1. replace (bv_unsigned a + 1 + Z.of_nat j) with (bv_unsigned a + Z.of_nat (S j)) by lia.
    apply Hall. lia.
Qed.

Lemma land_shl_disjoint : forall a b k, (0 <= a)%Z -> (0 <= k)%Z -> (0 <= b < 2 ^ k)%Z ->
  Z.land (a * 2 ^ k) b = 0%Z.
Proof.
  intros a b k Ha Hk Hb. apply Z.bits_inj'. intros i Hi.
  rewrite Z.land_spec, Z.bits_0.
  destruct (Z.lt_ge_cases i k) as [Hl|Hh].
  - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
  - rewrite (Z_testbit_high k b i) by lia. apply Bool.andb_false_r.
Qed.

Lemma lor_shl_disjoint : forall a b k, (0 <= a)%Z -> (0 <= k)%Z -> (0 <= b < 2 ^ k)%Z ->
  Z.lor (a * 2 ^ k) b = (a * 2 ^ k + b)%Z.
Proof.
  intros a b k Ha Hk Hb.
  rewrite <- Z.lxor_lor by (apply land_shl_disjoint; lia).
  symmetry. apply Z.add_nocarry_lxor. apply land_shl_disjoint; lia.
Qed.

Lemma Z_to_le_bytes_of_bytes : forall bs,
  Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b rest IH]; [reflexivity|].
  cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range _ b) as Hb. change (bv_modulus 8) with 256%Z in Hb.
  pose proof (bytes_le_to_Z_nonneg rest) as Hr.
  assert (Hlor : Z.lor (bv_unsigned b) (Z.shiftl (bytes_le_to_Z rest) 8) = bv_unsigned b + 2 ^ 8 * bytes_le_to_Z rest).
  { rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.lor_comm. rewrite lor_shl_disjoint by lia. lia. }
  rewrite Hlor. f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with (2 ^ 8).
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    change (2 ^ 8) with 256 in *. lia.
  - rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256 in *.
    replace ((bv_unsigned b + 256 * bytes_le_to_Z rest) / 256) with (bytes_le_to_Z rest) by lia. exact IH.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma word_to_le_bytes_of_bytes : forall bs,
  (length bs <= 8)%nat ->
  word_to_le_bytes (length bs) (Z_to_bv 64 (bytes_le_to_Z bs)) = bs.
Proof.
  intros bs Hlen. unfold word_to_le_bytes.
  pose proof (AX2S.bytes_le_to_Z_bound bs) as Hb.
  assert (Hlt : bytes_le_to_Z bs < 2 ^ 64).
  { eapply Z.lt_le_trans; [exact (proj2 Hb)|]. apply Z.pow_le_mono_r; lia. }
  rewrite u64_lit by lia. apply Z_to_le_bytes_of_bytes.
Qed.

Lemma word_to_le_bytes_of_bytes_n : forall n bs,
  length bs = n -> (n <= 8)%nat ->
  word_to_le_bytes n (Z_to_bv 64 (bytes_le_to_Z bs)) = bs.
Proof. intros n bs <- Hn. apply word_to_le_bytes_of_bytes. exact Hn. Qed.

Section KnowTests.
Variable segs : list Segment.

Lemma adenot_SA : forall E b off, adenot E (SA b off) = Z_to_bv 64 (estart E (SA b off)).
Proof. intros. unfold adenot, v_addi, estart. reflexivity. Qed.

Lemma kwritable_sound : forall E M allkn k b off n,
  know_ok segs E M allkn ->
  know_ok segs E M k -> kwritable allkn k b off n = true -> 0 <= n ->
  store_ok segs M (Z_to_bv 64 (estart E (SA b off))) (Z.to_nat n) = true
  /\ 0 <= estart E (SA b off) /\ estart E (SA b off) + n <= 2 ^ 64.
Proof.
  intros E M allkn k b off n Hall HK H Hn. induction k as [|K rest IH]; [discriminate|].
  apply Forall_cons_iff in HK as [HKK Hrest].
  destruct K; try exact (IH Hrest H).
  lazymatch type of H with context [KWr ?wa ?wl :: rest] => destruct wa as [wb wk]; rename wl into wn end.
  cbn [kwritable] in H.
  cbn [kentry_ok] in HKK. destruct HKK as [Hfl Hs]. pose proof Hfl as Hfl'. destruct Hfl' as (F1 & F2 & F3 & F4).
  unfold estart in Hs, F1, F2, F4 |- *. cbn [a_base a_off] in Hs, F1, F2, F4 |- *.
  assert (CORE : bv_unsigned (edenot E wb) + wk <= bv_unsigned (edenot E b) + off ->
                 bv_unsigned (edenot E b) + off + n <= bv_unsigned (edenot E wb) + wk + elenZ E wn ->
                 store_ok segs M (Z_to_bv 64 (bv_unsigned (edenot E b) + off)) (Z.to_nat n) = true
                 /\ 0 <= bv_unsigned (edenot E b) + off /\ bv_unsigned (edenot E b) + off + n <= 2 ^ 64).
  { intros A B. split; [|lia].
    replace (bv_unsigned (edenot E b) + off) with (bv_unsigned (edenot E wb) + wk + (bv_unsigned (edenot E b) + off - (bv_unsigned (edenot E wb) + wk))) by lia.
    apply Hs; [lia|]. rewrite Z2Nat.id by lia. lia. }
  lazymatch type of H with (if ?c0 then _ else _) = _ => destruct c0 eqn:Hc0 end.
  - destruct (expr_eqb b wb && Z.leb wk off)%bool eqn:H01; [|discriminate]. apply andb_prop in H01 as [H0 H1].
    apply expr_eqb_eq in H0. apply Z.leb_le in H1. subst wb.
    destruct (xlo allkn wn) as [wl|] eqn:Hx; [|discriminate]. apply Z.leb_le in Hc0.
    pose proof (xlo_sound segs E M allkn wn wl Hall Hx) as Hwl. unfold elenZ in *. apply CORE; lia.
  - lazymatch type of H with (if ?c1 then _ else _) = _ => destruct c1 eqn:Hc1; [|exact (IH Hrest H)] end.
    apply andb_prop in Hc1 as [Hnn Hxi]. apply andb_prop in Hnn as [Hn0 Hn1].
    apply Z.leb_le in Hn0. apply Z.ltb_lt in Hn1. unfold two64 in Hn1.
    destruct (xinside_sound segs E M allkn b off (ELit n) wb wk wn Hall Hxi) as [I1 I2].
    unfold elenZ in I2 at 1. cbn [edenot] in I2. rewrite u64_lit in I2 by lia.
    unfold estart in I1, I2. cbn [a_base a_off] in I1, I2. apply CORE; lia.
Qed.

Lemma kwritable_x_sound : forall E M allkn k b off n,
  know_ok segs E M allkn ->
  know_ok segs E M k -> kwritable_x allkn k b off n = true ->
  (forall m, Z.of_nat m <= elenZ E n ->
     store_ok segs M (Z_to_bv 64 (estart E (SA b off))) m = true)
  /\ 0 <= estart E (SA b off) /\ estart E (SA b off) + elenZ E n <= 2 ^ 64.
Proof.
  intros E M allkn k b off n Hall HK H. induction k as [|K rest IH]; [discriminate|].
  apply Forall_cons_iff in HK as [HKK Hrest].
  destruct K; try exact (IH Hrest H).
  lazymatch type of H with context [KWr ?wa ?wl :: rest] => destruct wa as [wb wk]; rename wl into wn end.
  cbn [kwritable_x] in H.
  assert (H2w : forall c1 c2 : bool, (if c1 then true else if c2 then true else kwritable_x allkn rest b off n) = true ->
                 (c1 || c2)%bool = true \/ kwritable_x allkn rest b off n = true)
    by (intros [|] [|]; cbn; auto).
  apply H2w in H. destruct H as [H|H]; [|exact (IH Hrest H)].
  cbn [kentry_ok] in HKK. destruct HKK as [Hfl Hs]. pose proof Hfl as Hfl'. destruct Hfl' as (F1 & F2 & F3 & F4).
  unfold estart in Hs, F1, F2, F4 |- *. cbn [a_base a_off] in Hs, F1, F2, F4 |- *.
  pose proof (u64_range (edenot E n)) as Hnr.
  assert (CORE : bv_unsigned (edenot E wb) + wk <= bv_unsigned (edenot E b) + off ->
                 bv_unsigned (edenot E b) + off + elenZ E n <= bv_unsigned (edenot E wb) + wk + elenZ E wn ->
                 (forall m, Z.of_nat m <= elenZ E n -> store_ok segs M (Z_to_bv 64 (bv_unsigned (edenot E b) + off)) m = true)
                 /\ 0 <= bv_unsigned (edenot E b) + off /\ bv_unsigned (edenot E b) + off + elenZ E n <= 2 ^ 64).
  { intros A B. split; [|unfold elenZ in *; lia]. intros m Hm.
    replace (bv_unsigned (edenot E b) + off) with (bv_unsigned (edenot E wb) + wk + (bv_unsigned (edenot E b) + off - (bv_unsigned (edenot E wb) + wk))) by lia.
    apply Hs; lia. }
  apply orb_prop in H as [H|H].
  - destruct (expr_eqb b wb && Z.leb wk off)%bool eqn:H01; [|discriminate]. apply andb_prop in H01 as [H0 H1].
    apply expr_eqb_eq in H0. apply Z.leb_le in H1. subst wb.
    destruct (xhi allkn n) as [nh|] eqn:Hxh; [|discriminate].
    destruct (xlo allkn wn) as [wl|] eqn:Hxl; [|discriminate]. apply Z.leb_le in H.
    pose proof (xhi_sound segs E M allkn n nh Hall Hxh). pose proof (xlo_sound segs E M allkn wn wl Hall Hxl).
    apply CORE; unfold elenZ in *; lia.
  - pose proof (xinside_sound segs E M allkn b off n wb wk wn Hall H) as [A B].
    unfold estart in A, B. cbn [a_base a_off] in A, B. apply CORE; lia.
Qed.

Lemma kzero_x_sound : forall E M allkn k b off n,
  know_ok segs E M allkn ->
  know_ok segs E M k -> kzero_x allkn k b off n = true ->
  (forall i, 0 <= i < elenZ E n -> M (Z_to_bv 64 (estart E (SA b off) + i)) = Some (Z_to_bv 8 0))
  /\ 0 <= estart E (SA b off) /\ estart E (SA b off) + elenZ E n <= 2 ^ 64.
Proof.
  intros E M allkn k b off n Hall HK H. induction k as [|K rest IH]; [discriminate|].
  apply Forall_cons_iff in HK as [HKK Hrest].
  destruct K; try exact (IH Hrest H).
  lazymatch type of H with context [KZero ?za ?zl :: rest] => destruct za as [zb zk]; rename zl into zn end.
  cbn [kzero_x] in H.
  assert (H2w : forall c1 c2 : bool, (if c1 then true else if c2 then true else kzero_x allkn rest b off n) = true ->
                 (c1 || c2)%bool = true \/ kzero_x allkn rest b off n = true)
    by (intros [|] [|]; cbn; auto).
  apply H2w in H. destruct H as [H|H]; [|exact (IH Hrest H)].
  cbn [kentry_ok] in HKK. destruct HKK as [Hfl Hz]. pose proof Hfl as Hfl'. destruct Hfl' as (F1 & F2 & F3 & F4).
  unfold estart in Hz, F1, F2, F4 |- *. cbn [a_base a_off] in Hz, F1, F2, F4 |- *.
  pose proof (u64_range (edenot E n)) as Hnr.
  assert (CORE : bv_unsigned (edenot E zb) + zk <= bv_unsigned (edenot E b) + off ->
                 bv_unsigned (edenot E b) + off + elenZ E n <= bv_unsigned (edenot E zb) + zk + elenZ E zn ->
                 (forall i, 0 <= i < elenZ E n -> M (Z_to_bv 64 (bv_unsigned (edenot E b) + off + i)) = Some (Z_to_bv 8 0))
                 /\ 0 <= bv_unsigned (edenot E b) + off /\ bv_unsigned (edenot E b) + off + elenZ E n <= 2 ^ 64).
  { intros A B. split; [|unfold elenZ in *; lia]. intros i Hi.
    replace (bv_unsigned (edenot E b) + off + i) with (bv_unsigned (edenot E zb) + zk + (bv_unsigned (edenot E b) + off - (bv_unsigned (edenot E zb) + zk) + i)) by lia.
    apply Hz. lia. }
  apply orb_prop in H as [H|H].
  - destruct (expr_eqb b zb && Z.leb zk off)%bool eqn:H01; [|discriminate]. apply andb_prop in H01 as [H0 H1].
    apply expr_eqb_eq in H0. apply Z.leb_le in H1. subst zb.
    destruct (xhi allkn n) as [nh|] eqn:Hxh; [|discriminate].
    destruct (xlo allkn zn) as [zl|] eqn:Hxl; [|discriminate]. apply Z.leb_le in H.
    pose proof (xhi_sound segs E M allkn n nh Hall Hxh). pose proof (xlo_sound segs E M allkn zn zl Hall Hxl).
    apply CORE; unfold elenZ in *; lia.
  - pose proof (xinside_sound segs E M allkn b off n zb zk zn Hall H) as [A B].
    unfold estart in A, B. cbn [a_base a_off] in A, B. apply CORE; lia.
Qed.

Lemma kimg_cut_sound : forall E M k a n,
  know_ok segs E M k -> know_ok segs E M (kimg_cut k a n).
Proof.
  intros E M k a n HK. unfold kimg_cut, know_ok. apply Forall_flat_map. apply Forall_forall. intros K Hin.
  pose proof (proj1 (Forall_forall _ _) HK K Hin) as HKK.
  unfold kimg_cut1. destruct K; try (apply Forall_one; exact HKK).
  lazymatch goal with |- context [KImg ?l ?h] => rename l into lo; rename h into hi end.
  destruct (Z.leb hi a || Z.leb (a + n) lo)%bool eqn:Hc; [apply Forall_one; exact HKK|].
  apply orb_false_iff in Hc as [Hc1 Hc2]. apply Z.leb_gt in Hc1. apply Z.leb_gt in Hc2.
  cbn [kentry_ok] in HKK. destruct HKK as (H0 & Hhi & Hnone).
  apply Forall_app. split.
  - destruct (Z.ltb lo a) eqn:Hl; [|constructor]. apply Z.ltb_lt in Hl. apply Forall_one. cbn [kentry_ok].
    split; [lia|]. split; [lia|]. intros i Hi. apply Hnone. lia.
  - destruct (Z.ltb (a + n) hi) eqn:Hh; [|constructor]. apply Z.ltb_lt in Hh. apply Forall_one. cbn [kentry_ok].
    split; [lia|]. split; [lia|]. intros i Hi. apply Hnone. lia.
Qed.

Definition piece_ok (E : env) (M : word -> option byte) (b : expr) (off : Z) (w : nat) (v : expr) : Prop :=
  exists bs, rdn segs M (Z_to_bv 64 (estart E (SA b off))) w = Some bs /\ length bs = w
             /\ word_to_le_bytes w (edenot E v) = bs.

Lemma lookup_piece : forall E M k b off w v hs,
  know_ok segs E M k -> (1 <= w <= 8)%nat ->
  know_lookup segs k b off w false [] [] = LHit v [] hs ->
  flat E (SA b off) (Z.of_nat w) ->
  piece_ok E M b off w v.
Proof.
  intros E M k b off w v hs HK Hw HL Hfl.
  pose proof (know_lookup_sound segs E M k b off w false [] [] HK ltac:(lia) ltac:(lia)) as X.
  rewrite HL in X. destruct (X ltac:(constructor) Hfl) as (bs & Hrd & Hlen & Hv).
  exists bs. rewrite <- adenot_SA. split; [exact Hrd|]. split; [exact Hlen|].
  unfold extz in Hv. rewrite <- Hv, <- Hlen. apply word_to_le_bytes_of_bytes. lia.
Qed.

Lemma kread8e_piece : forall E M k b off v,
  know_ok segs E M k -> kread8e segs k b off = Some v -> flat E (SA b off) 8 ->
  piece_ok E M b off 8 v.
Proof.
  intros E M k b off v HK H Hfl. unfold kread8e in H.
  destruct (know_lookup segs k b off 8 false [] []) as [v' scs hs|scs hs|] eqn:HL; try discriminate.
  destruct scs; [|discriminate]. injection H as ->.
  eapply lookup_piece; [exact HK | lia | exact HL | exact Hfl].
Qed.

Lemma kreadZ1_byte : forall E M k b off z,
  know_ok segs E M k -> kreadZ segs k b off 1 = Some z -> flat E (SA b off) 1 ->
  rdn segs M (Z_to_bv 64 (estart E (SA b off))) 1 = Some [Z_to_bv 8 z] /\ 0 <= z < 256.
Proof.
  intros E M k b off z HK H Hfl. unfold kreadZ in H.
  destruct (know_lookup segs k b off 1 false [] []) as [v' scs hs|scs hs|] eqn:HL; try discriminate.
  destruct v' as [z0| | | | | | |]; try discriminate. destruct scs; [|discriminate]. injection H as <-.
  pose proof (know_lookup_sound segs E M k b off 1 false [] [] HK ltac:(lia) ltac:(lia)) as X.
  rewrite HL in X. destruct (X ltac:(constructor) Hfl) as (bs & Hrd & Hlen & Hv).
  destruct bs as [|b0 [|]]; try discriminate.
  cbn [edenot] in Hv. unfold extz in Hv. rewrite bytes_le_single in Hv.
  apply (f_equal bv_unsigned) in Hv. rewrite !u_lit64 in Hv.
  pose proof (bv_unsigned_in_range _ b0) as Hr. change (bv_modulus 8) with 256 in Hr.
  rewrite (Z.mod_small (bv_unsigned b0)) in Hv by (unfold two64; lia).
  split; [|rewrite <- Hv; lia]. rewrite <- adenot_SA, Hrd. f_equal. f_equal. apply bv_eq.
  rewrite Z_to_bv_unsigned, <- Hv. symmetry. apply bv_wrap_small. change (bv_modulus 8) with 256. lia.
Qed.

Lemma kread_bytes_sound : forall E M k len b off zs,
  know_ok segs E M k -> kread_bytes segs len k b off = Some zs ->
  0 <= estart E (SA b off) -> estart E (SA b off) + Z.of_nat len <= 2 ^ 64 ->
  rdn segs M (Z_to_bv 64 (estart E (SA b off))) len = Some (map (fun z => Z_to_bv 8 z) zs)
  /\ length zs = len /\ Forall (fun z => 0 <= z < 256) zs.
Proof.
  intros E M k len. induction len as [|len IH]; intros b off zs HK H Hlo Hhi.
  - cbn in H. injection H as <-. split; [reflexivity|]. split; [reflexivity | constructor].
  - cbn [kread_bytes] in H.
    destruct (kreadZ segs k b off 1) as [z|] eqn:Hz; [|discriminate].
    destruct (kread_bytes segs len k b (off + 1)) as [rest|] eqn:Hrest; [|discriminate].
    injection H as <-.
    assert (Hfl : flat E (SA b off) 1) by (unfold flat; lia).
    destruct (kreadZ1_byte E M k b off z HK Hz Hfl) as [Hrd Hzr].
    destruct (IH b (off + 1) rest HK Hrest ltac:(unfold estart in *; cbn [a_base a_off] in *; lia)
                 ltac:(unfold estart in *; cbn [a_base a_off] in *; lia)) as (Hrd2 & Hlen & Hall).
    split; [| split; [cbn; lia | constructor; assumption]].
    change (S len) with (1 + len)%nat. cbn [map].
    change (Z_to_bv 8 z :: map (fun z0 : Z => Z_to_bv 8 z0) rest) with ([Z_to_bv 8 z] ++ map (fun z0 : Z => Z_to_bv 8 z0) rest).
    eapply rdn_app; [exact Hrd|].
    replace (Z_to_bv 64 (estart E (SA b off)) + nat_to_word 1)%bv with (Z_to_bv 64 (estart E (SA b (off + 1)))); [exact Hrd2|].
    apply bv_eq. unfold nat_to_word, estart. cbn [a_base a_off]. rewrite bv_add_unsigned, !Z_to_bv_unsigned, !bv_wrap64_mod.
    change (Z.of_nat 1) with 1. rewrite (Z.mod_small 1) by lia.
    rewrite Z.add_mod_idemp_l by lia. f_equal. lia.
Qed.

Lemma zbytes_of_small : forall zs, Forall (fun z => 0 <= z < 256) zs ->
  zbytes_le_to_Z zs = bytes_le_to_Z (map (fun z => Z_to_bv 8 z) zs).
Proof.
  intros zs Hall. rewrite <- zbytes_map. rewrite map_map. f_equal.
  induction Hall as [|z rest Hz Hrest IH]; [reflexivity|]. cbn [map]. f_equal; [|exact IH].
  symmetry. rewrite Z_to_bv_unsigned. apply bv_wrap_small. change (bv_modulus 8) with 256. lia.
Qed.

Lemma copy_facts_sound : forall E M k sb db fuel sk dk n kc,
  know_ok segs E M k ->
  copy_facts segs fuel k sb sk db dk n = Some kc -> 0 <= n -> (Z.to_nat n <= fuel)%nat ->
  0 <= estart E (SA sb sk) -> estart E (SA sb sk) + n <= 2 ^ 64 ->
  0 <= estart E (SA db dk) -> estart E (SA db dk) + n <= 2 ^ 64 ->
  exists bs, length bs = Z.to_nat n
    /\ rdn segs M (Z_to_bv 64 (estart E (SA sb sk))) (Z.to_nat n) = Some bs
    /\ forall M', rdn segs M' (Z_to_bv 64 (estart E (SA db dk))) (Z.to_nat n) = Some bs -> know_ok segs E M' kc.
Proof.
  intros E M k sb db fuel. induction fuel as [|f IH]; intros sk dk n kc HK H Hn Hfuel Slo Shi Dlo Dhi.
  - cbn [copy_facts] in H. injection H as <-. assert (n = 0) by lia. subst n.
    exists []. split; [reflexivity|]. split; [reflexivity|]. intros M' _. constructor.
  - cbn [copy_facts] in H.

    assert (STEP : forall (w : nat) v kr,
      (1 <= w <= 8)%nat -> Z.of_nat w <= n ->
      piece_ok E M sb sk w v ->
      copy_facts segs f k sb (sk + Z.of_nat w) db (dk + Z.of_nat w) (n - Z.of_nat w) = Some kr ->
      kc = KWord (SA db dk) w v :: kr ->
      exists bs, length bs = Z.to_nat n
        /\ rdn segs M (Z_to_bv 64 (estart E (SA sb sk))) (Z.to_nat n) = Some bs
        /\ forall M', rdn segs M' (Z_to_bv 64 (estart E (SA db dk))) (Z.to_nat n) = Some bs -> know_ok segs E M' kc).
    { intros w v kr Hw Hwn (bsP & HrdP & HlenP & HvP) Hr ->.
      assert (ES : estart E (SA sb (sk + Z.of_nat w)) = estart E (SA sb sk) + Z.of_nat w) by (unfold estart; cbn [a_base a_off]; lia).
      assert (ED : estart E (SA db (dk + Z.of_nat w)) = estart E (SA db dk) + Z.of_nat w) by (unfold estart; cbn [a_base a_off]; lia).
      destruct (IH (sk + Z.of_nat w) (dk + Z.of_nat w) (n - Z.of_nat w) kr HK Hr ltac:(lia) ltac:(lia)
                   ltac:(rewrite ES; lia) ltac:(rewrite ES; lia) ltac:(rewrite ED; lia) ltac:(rewrite ED; lia))
        as (bsR & HlenR & HrdR & HKR).
      exists (bsP ++ bsR). split; [rewrite length_app; lia|]. split.
      - replace (Z.to_nat n) with (w + Z.to_nat (n - Z.of_nat w))%nat by lia.
        apply rdn_app; [rewrite <- HlenP at 1; rewrite HlenP; exact HrdP|].
        rewrite ES in HrdR.
        replace (Z_to_bv 64 (estart E (SA sb sk)) + nat_to_word w)%bv with (Z_to_bv 64 (estart E (SA sb sk) + Z.of_nat w)); [exact HrdR|].
        apply bv_eq. unfold nat_to_word. rewrite bv_add_unsigned, !Z_to_bv_unsigned, !bv_wrap64_mod.
        rewrite (Z.mod_small (Z.of_nat w)) by lia. rewrite Z.add_mod_idemp_l by lia. reflexivity.
      - intros M' HM'. constructor.
        + cbn [kentry_ok]. split; [lia|]. split; [unfold flat; lia|].
          rewrite adenot_SA, HvP.
          pose proof (rdn_firstn segs M' (Z.to_nat n) _ _ w HM' ltac:(lia)) as F.
          rewrite F. f_equal. rewrite firstn_app, HlenP, Nat.sub_diag. cbn [firstn]. rewrite firstn_all2 by lia. apply app_nil_r.
        + apply HKR. rewrite ED.
          pose proof (rdn_skipn segs M' (Z.to_nat n) _ _ w HM' ltac:(lia)) as Sk.
          replace (Z.to_nat (n - Z.of_nat w)) with (Z.to_nat n - w)%nat by lia.
          replace (Z_to_bv 64 (estart E (SA db dk) + Z.of_nat w)) with (Z_to_bv 64 (estart E (SA db dk)) + nat_to_word w)%bv.
          2:{ apply bv_eq. unfold nat_to_word. rewrite bv_add_unsigned, !Z_to_bv_unsigned, !bv_wrap64_mod.
              rewrite (Z.mod_small (Z.of_nat w)) by lia. rewrite Z.add_mod_idemp_l by lia. reflexivity. }
          rewrite Sk. f_equal. rewrite skipn_app, HlenP, Nat.sub_diag. cbn [skipn]. rewrite skipn_all2 by lia. reflexivity. }
    match type of H with (if ?c then _ else _) = _ => destruct c eqn:H8 end.
    + apply andb_prop in H8 as [H8 Hknown]. apply Z.leb_le in H8.
      destruct (copy_facts segs f k sb (sk + 8) db (dk + 8) (n - 8)) as [kr|] eqn:Hr;
        [|destruct (kread8e segs k sb sk); [discriminate|]; destruct (kread_bytes segs 8 k sb sk); discriminate].
      assert (Hfl8 : flat E (SA sb sk) 8) by (unfold flat; lia).
      destruct (kread8e segs k sb sk) as [v|] eqn:Hv.
      * injection H as <-. apply (STEP 8%nat v kr); [lia | lia | | exact Hr | reflexivity].
        eapply kread8e_piece; [exact HK | exact Hv | exact Hfl8].
      * destruct (kread_bytes segs 8 k sb sk) as [zs|] eqn:Hzs; [|discriminate]. injection H as <-.
        apply (STEP 8%nat (ELit (zbytes_le_to_Z zs)) kr); [lia | lia | | exact Hr | reflexivity].
        destruct (kread_bytes_sound E M k 8 sb sk zs HK Hzs ltac:(lia) ltac:(lia)) as (Hrd & Hlen & Hsmall).
        exists (map (fun z => Z_to_bv 8 z) zs). split; [exact Hrd|]. split; [rewrite length_map; exact Hlen|].
        cbn [edenot]. rewrite (zbytes_of_small zs Hsmall).
        replace 8%nat with (length (map (fun z : Z => Z_to_bv 8 z) zs)) at 1 by (rewrite length_map; exact Hlen).
        apply word_to_le_bytes_of_bytes. rewrite length_map. lia.
    + clear H8. destruct (Z.leb 1 n) eqn:H1.
      * apply Z.leb_le in H1.
        destruct (know_lookup segs k sb sk 1 false [] []) as [v scs hs|scs hs|] eqn:HL; try discriminate.
        destruct scs; [|discriminate].
        destruct (copy_facts segs f k sb (sk + 1) db (dk + 1) (n - 1)) as [kr|] eqn:Hr; [|discriminate].
        injection H as <-. apply (STEP 1%nat v kr); [lia | lia | | exact Hr | reflexivity].
        eapply lookup_piece; [exact HK | lia | exact HL | unfold flat; lia].
      * injection H as <-. apply Z.leb_gt in H1. assert (n = 0) by lia. subst n.
        exists []. split; [reflexivity|]. split; [reflexivity|]. intros M' _. constructor.
Qed.

End KnowTests.





Definition apsx_set_rom (r : word -> option byte) (ms : machine_state) : machine_state :=
  {| ms_regs := ms_regs ms; ms_fregs := ms_fregs ms; ms_pc_val := ms_pc_val ms;
     ms_svc_pending := ms_svc_pending ms; ms_resv := ms_resv ms; ms_fcsr := ms_fcsr ms;
     ms_mem := ms_mem ms; ms_rom := r |}.

Lemma apsx_dec_set_rom : forall sg r st w st',
  drop_access_report (decode_exec_accesses sg st w) = MachineOk st' ->
  drop_access_report (decode_exec_accesses sg (apsx_set_rom r st) w) = MachineOk (apsx_set_rom r st').
Proof.
  intros sg r st w st'. unfold decode_exec_accesses.
  cbn [apsx_set_rom ms_regs ms_fregs ms_pc_val ms_fcsr ms_resv ms_mem ms_rom ms_svc_pending].
  destruct (is_ecall w).
  - cbn [drop_access_report access_value]. intro H. injection H as <-. reflexivity.
  - destruct (decode_any w) as [[i isz]|]; [|destruct (is_defined_illegal w); cbn [drop_access_report]; intro H; discriminate H].
    lazymatch goal with |- context [interp_eff_accesses sg ?t0 ?m0] =>
      destruct (interp_eff_accesses sg t0 m0) as [rep| |] end;
      [| cbn [drop_access_report]; intro H; discriminate H | cbn [drop_access_report]; intro H; discriminate H].
    destruct (access_value _ rep) as [c m']. cbn [drop_access_report access_value].
    intro H. injection H as <-. reflexivity.
Qed.

Lemma apsx_fetch_failure_not_ok : forall segs m a st, fetch_failure segs m a <> MachineOk st.
Proof.
  intros segs m a st. unfold fetch_failure. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; discriminate.
Qed.

Lemma apsx_step_set_rom : forall sg r st st',
  RiscvSemantics.step sg st = MachineOk st' -> RiscvSemantics.step sg (apsx_set_rom r st) = MachineOk (apsx_set_rom r st').
Proof.
  intros sg r st st'. unfold RiscvSemantics.step, step_accesses.
  change (ms_pc (apsx_set_rom r st)) with (ms_pc st). change (ms_mem (apsx_set_rom r st)) with (ms_mem st).
  destruct (fetch_word sg (ms_pc st)) as [w|]; [apply apsx_dec_set_rom|].
  destruct (fetch_word_ov sg (ms_mem st) (ms_pc st)) as [w|]; [apply apsx_dec_set_rom|].
  destruct (fetch_tail_any sg (ms_mem st) (ms_pc st)) as [w|]; [apply apsx_dec_set_rom|].
  destruct (fetch_failure sg (ms_mem st) (ms_pc st)) eqn:FF; cbn [drop_access_report]; intro H; try discriminate H.
  exfalso. exact (apsx_fetch_failure_not_ok _ _ _ _ FF).
Qed.

Lemma apsx_msteps_set_rom : forall sg r ms ms', msteps sg ms ms' -> msteps sg (apsx_set_rom r ms) (apsx_set_rom r ms').
Proof.
  intros sg r ms ms' H. induction H as [ms0|ms0 ms1 ms2 Hsvc Hst Hrest IH].
  - apply mst_refl.
  - eapply mst_step; [exact Hsvc | exact (apsx_step_set_rom sg r _ _ Hst) | exact IH].
Qed.

Section Sound.
Variable SEGS : list Segment.
Variable VSEGS : list Segment.
Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.
Variable A : atable.
Variable nx0 : nat.
Variable LIMIT : Z. Variable rz : Z.
Hypothesis SEGS_wx : wx_segs_nowrap SEGS.
Hypothesis SEGS_in_hull : forall a : word, in_hull A (bv_unsigned a) = false -> find_segment SEGS (bv_unsigned a) 1 = None.

Definition res_len_okP : Prop := length (segments_reserved SEGS) = n_res A.
Definition hull_okP : Prop := 0 <= img_lo A /\ img_lo A mod 4096 = 0 /\ img_hi A mod 4096 = 0 /\ img_hi A <= KHI.
Hypothesis RES_len : res_len_okP.
Hypothesis HULL_ok : hull_okP.
Variable SINV : env -> (word -> option byte) -> Prop.
Variable argH : env -> word -> bool.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Hypothesis argH_agree : forall E E' (a : word), env_agree nx0 E E' -> argH E a = argH E' a.
Hypothesis SINV_frame : forall E M M', (forall a, argH E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
Hypothesis SINV_agree : forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M.

Variable FS0 : Fs.Fs.

Definition segs_wr_ok : Prop := forall seg, In seg SEGS -> seg_writable seg = true -> seg_readable seg = true.
Hypothesis SEGS_wr : segs_wr_ok.

#[local] Notation cfg := (cfg_of (SEGS ++ VSEGS)) (only parsing).
#[local] Notation CSOK := (cs_ok SEGS A nx0 LIMIT SINV argH FS0) (only parsing).
#[local] Notation HID := (hid A argH) (only parsing).
#[local] Notation MR := (Mr A argH) (only parsing).

#[local] Ltac aps_fill :=
  first [eassumption | exact (fun _ : nat => @None acs) | exact (fun _ _ _ => None) | exact (fun _ _ => None) | exact (fun _ => None)
        | exact 0%nat | exact 0%Z | exact nx0 | exact LIMIT].

Lemma w_reg_sound : forall E cs R FULL model n,
  CSOK E cs R FULL model -> (0 < n < 32)%nat -> getr R (Z_to_bv 5 (Z.of_nat n)) = edenot E (reg cs n).
Proof. intros. eapply reg_sound; try eassumption. Unshelve. all: aps_fill. Qed.

Lemma w_reg_lit_sound : forall E cs R FULL model n z,
  CSOK E cs R FULL model -> (0 < n < 32)%nat -> reg_lit cs n = Some z ->
  getr R (Z_to_bv 5 (Z.of_nat n)) = Z_to_bv 64 z /\ 0 <= z < two64.
Proof. intros. eapply reg_lit_sound; try eassumption. Unshelve. all: aps_fill. Qed.

Lemma w_split_lit_denot : forall E e b k, split_lit e = (b, k) ->
  edenot E e = Z_to_bv 64 (bv_unsigned (edenot E b) + k).
Proof. intros. eapply split_lit_denot; try eassumption. Unshelve. all: aps_fill. Qed.

Lemma w_know_ok_havoc : forall E M M' k b o n,
  know_ok SEGS E M k ->
  (forall x : word, bv_unsigned x < estart E (SA b o) \/ estart E (SA b o) + elenZ E n <= bv_unsigned x -> M' x = M x) ->
  mem_grows M M' ->
  know_ok SEGS E M' (kn_havoc k b o n).
Proof. intros. eapply know_ok_havoc; try eassumption. Unshelve. all: aps_fill. Qed.

Lemma w_flat_x_sound : forall E M k b off n,
  know_ok SEGS E M k -> flat_x k b off n = true ->
  0 <= estart E (SA b off) /\ estart E (SA b off) + bv_unsigned (edenot E n) <= 2 ^ 64 /\ 0 < bv_unsigned (edenot E n).
Proof. intros. eapply flat_x_sound; try eassumption. Unshelve. all: aps_fill. Qed.

Lemma w_env_agree_le : forall b b' E E', env_agree b' E E' -> (b <= b')%nat -> env_agree b E E'.
Proof. intros b b' E E' [Hv Hb] Hle. split; [|exact Hb]. intros n Hn. apply Hv. lia. Qed.

Lemma w_cs_ok_agree : forall E E' cs R FULL model,
  env_agree (nxt cs) E E' -> fresh_ok nx0 cs = true -> CSOK E cs R FULL model -> CSOK E' cs R FULL model.
Proof. intros. eapply cs_ok_agree; try eassumption. Unshelve. all: aps_fill. Qed.

Lemma w_hid_agree : forall b E E' cs model,
  env_agree b E E' -> (nx0 <= b)%nat -> pairs_vars_lt b (a_vis cs ++ a_ghost cs) = true ->
  HID E' cs model = HID E cs model.
Proof. intros. eapply hid_agree; try eassumption. Unshelve. all: aps_fill. Qed.

Lemma w_cs_ok_frame : forall E cs R FULL model ss' R' FULL' model',
  CSOK E cs R FULL model -> same_but_materialized model model' -> MInv (allowA A E cs) model' ->
  regs_ok E (s_regs ss') R' -> s_log ss' = [] ->
  know_ok SEGS E (MR E cs model FULL') (s_know ss') ->
  (forall a, HID E cs model a = true -> FULL' a = FULL a) ->
  CSOK E (with_ss cs ss') R' FULL' model'.
Proof. intros. eapply cs_ok_frame; try eassumption. Unshelve. all: aps_fill. Qed.

Lemma w_lazy_cover_cs : forall E cs R FULL model,
  CSOK E cs R FULL model -> lazy_cover (HID E cs model) (m_vm_lazy model) (allowA A E cs).
Proof. intros. eapply lazy_cover_cs; try eassumption. Unshelve. all: aps_fill. Qed.

Lemma w_A_wf_allowA : forall E cs, A_wf (allowA A E cs).
Proof. intros. eapply A_wf_allowA; try eassumption. Unshelve. all: aps_fill. Qed.

Lemma w_H_off_segments_cs : forall E cs model, H_off_segments SEGS (HID E cs model).
Proof. intros. eapply H_off_segments_cs; try eassumption. Unshelve. all: aps_fill. Qed.

Lemma w_fresh_ok_parts : forall cs, fresh_ok nx0 cs = true ->
  AP.sr_vars_lt (nxt cs) (s_regs (a_ss cs)) = true /\ AP.kn_vars_lt (nxt cs) (kn cs) = true
  /\ maps_vars_lt (nxt cs) (a_maps cs) = true /\ pairs_vars_lt (nxt cs) (a_vis cs ++ a_ghost cs) = true
  /\ AP.expr_vars_lt (nxt cs) (a_brk cs) = true /\ fd_vars_lt (nxt cs) (a_fd cs) = true /\ (nx0 <= nxt cs)%nat.
Proof. intros. eapply fresh_ok_parts; try eassumption. Unshelve. all: aps_fill. Qed.

Lemma find_segment_In : forall segs a n seg, find_segment segs a n = Some seg -> In seg segs.
Proof.
  intros segs a n seg. induction segs as [|s0 rest IH]; cbn [find_segment]; intros H; [discriminate|].
  destruct (Z.leb (Z.of_N (seg_base s0)) a && Z.leb (a + n) (Z.of_N (seg_base s0) + Z.of_N (seg_size s0)))%bool.
  - injection H as <-. left. reflexivity.
  - right. apply IH. exact H.
Qed.

Lemma wview_rd1 : forall M (a : word) b,
  wview SEGS M a = Some b ->
  (match M a with Some b0 => Some b0 | None => seg_rom SEGS a end) = Some b.
Proof.
  intros M a b H. unfold wview in H. destruct (M a) as [b0|]; [exact H|].
  unfold seg_rom, memory_read. change (Z.of_N 1) with 1.
  destruct (find_segment SEGS (bv_unsigned a) 1) as [seg|] eqn:Hf; [|discriminate].
  destruct (seg_writable seg) eqn:Hw; [|discriminate].
  rewrite (SEGS_wr seg (find_segment_In _ _ _ _ Hf) Hw).
  change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes]. rewrite H. reflexivity.
Qed.

Lemma store_ok_rdn : forall n M (a : word),
  bv_unsigned a + Z.of_nat n <= 2 ^ 64 ->
  store_ok SEGS M a n = true ->
  exists bs, rdn SEGS M a n = Some bs /\ length bs = n.
Proof.
  induction n as [|n IH]; intros M a Hnw Hst.
  - exists []. split; reflexivity.
  - cbn [store_ok] in Hst. destruct (wview SEGS M a) as [b|] eqn:Hv; [|discriminate].
    cbn [rdn]. rewrite (wview_rd1 M a b Hv).
    destruct n as [|n'].
    + exists [b]. split; reflexivity.
    + assert (Hu1 : bv_unsigned (a + 1)%bv = bv_unsigned a + 1) by (apply u_add1; lia).
      destruct (IH M (a + 1)%bv ltac:(rewrite Hu1; lia) Hst) as (bs & Hrd & Hlen).
      rewrite Hrd. exists (b :: bs). split; [reflexivity | cbn; lia].
Qed.

Lemma call_core : forall cs E E' R FULL model T (ret : Z) sr2 k' nx2 regs' MR',
  CSOK E cs R FULL model ->
  fresh_ok nx0 cs = true ->
  env_agree (nxt cs) E E' ->
  msteps SEGS (mkst R (Z_to_bv 64 (pc cs)) (MR E cs model FULL) (seg_rom SEGS))
              (mkst regs' (Z_to_bv 64 ret) MR' (seg_rom SEGS)) ->
  regs_ok E' sr2 regs' ->
  know_ok SEGS E' MR' k' ->
  (forall R' FULL' model',
      CSOK E' (with_ss cs (mk_ss ret sr2 k' nx2)) R' FULL' model' -> m_fs model' = m_fs model ->
      srealizes (SEGS ++ VSEGS) (cfg R' ret FULL' model') T) ->
  srealizes (SEGS ++ VSEGS) (cfg R (pc cs) FULL model) T.
Proof.
  intros cs E E' R FULL model T ret sr2 k' nx2 regs' MR' HC Hfresh Hag Hms HR' HK' Hk.
  destruct (w_fresh_ok_parts cs Hfresh) as (Fsr & Fkn & Fmaps & Fallow & Fbrk & Ffd & Fle).
  set (H := HID E cs model).
  unfold cfg_of.
  apply (srz_msteps_restricted_T SEGS H
           (w_H_off_segments_cs E cs model) SEGS_wx VSEGS VSEGS_nx (allowA A E cs)
           (mkst R (Z_to_bv 64 (pc cs)) FULL (seg_rom (SEGS ++ VSEGS))) (mkst regs' (Z_to_bv 64 ret) MR' (seg_rom (SEGS ++ VSEGS))) model T
           (w_lazy_cover_cs E cs R FULL model HC)
           (w_A_wf_allowA E cs)
           (co_minv _ _ _ _ _ _ _ _ _ _ _ _ HC) (co_halt _ _ _ _ _ _ _ _ _ _ _ _ HC)).
  - rewrite restrict_mkst. exact (apsx_msteps_set_rom SEGS (seg_rom (SEGS ++ VSEGS)) _ _ Hms).
  - intros model' Hinv' Hsame Hclean.
    set (FULL' := munrestrict H FULL MR').
    change (unrestrict H (ms_mem (mkst R (Z_to_bv 64 (pc cs)) FULL (seg_rom (SEGS ++ VSEGS)))) (mkst regs' (Z_to_bv 64 ret) MR' (seg_rom (SEGS ++ VSEGS))))
      with (mkst regs' (Z_to_bv 64 ret) FULL' (seg_rom (SEGS ++ VSEGS))).
    apply (Hk regs' FULL' model').
    + pose proof (w_cs_ok_agree E E' cs R FULL model Hag Hfresh HC) as HC1.
      pose proof (w_hid_agree (nxt cs) E E' cs model Hag Fle Fallow) as HH.
      eapply (w_cs_ok_frame E' cs R FULL model _ regs' FULL' model' HC1 Hsame).
      * rewrite (allowA_agree A (nxt cs) E E' cs Hag Fallow). exact Hinv'.
      * exact HR'.
      * reflexivity.
      * cbn [s_know mk_ss]. unfold Mr. rewrite HH.
        fold H. unfold FULL'. rewrite (mrestrict_munrestrict_clean H FULL MR') by (intros a Ha; exact (Hclean a Ha)).
        exact HK'.
      * intros a Ha. rewrite HH in Ha.
        unfold FULL', munrestrict. fold H in Ha. rewrite Ha. reflexivity.
    + apply (same_but_materialized_frame _ _ Hsame).
Qed.

Lemma sr_vars_lt_fresh : forall rs sr nx b,
  AP.sr_vars_lt b sr = true -> (nx + length rs <= b)%nat -> AP.sr_vars_lt b (sr_fresh sr rs nx) = true.
Proof.
  induction rs as [|r rest IH]; intros sr nx b Hsr Hb; cbn [sr_fresh length] in *; [exact Hsr|].
  apply IH; [|lia]. apply sr_vars_lt_upd; [exact Hsr|]. cbn [AP.expr_vars_lt]. apply Nat.ltb_lt. lia.
Qed.

Lemma call_node_sound : forall cs cs' E R FULL model T (ret : Z) rv k' regs' MR',
  CSOK E cs R FULL model ->
  after_call nx0 cs ret rv k' = Some cs' ->
  msteps SEGS (mkst R (Z_to_bv 64 (pc cs)) (MR E cs model FULL) (seg_rom SEGS))
              (mkst regs' (Z_to_bv 64 ret) MR' (seg_rom SEGS)) ->
  kept_ok R regs' ->
  match rv with Some e => getr regs' (Z_to_bv 5 10) = edenot E e | None => True end ->
  know_ok SEGS E MR' k' ->
  (forall E' R' FULL' model',
      env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> CSOK E' cs' R' FULL' model' -> m_fs model' = m_fs model ->
      srealizes (SEGS ++ VSEGS) (cfg R' (pc cs') FULL' model') T) ->
  srealizes (SEGS ++ VSEGS) (cfg R (pc cs) FULL model) T.
Proof.
  intros cs cs' E R FULL model T ret rv k' regs' MR' HC Hac Hms Hkept Hrv HK' Hk.
  unfold after_call in Hac.
  match type of Hac with context [if ?c then _ else _] => destruct c eqn:Hc; [|discriminate] end.
  apply andb_prop in Hc as [Hc Hrvv]. apply andb_prop in Hc as [Hfresh Hkv].
  injection Hac as <-.
  destruct (w_fresh_ok_parts cs Hfresh) as (Fsr & Fkn & Fmaps & Fallow & Fbrk & Ffd & Fle).
  set (E' := ext_call E (nxt cs) regs').
  pose proof (ext_call_agree E (nxt cs) regs') as Hag. fold E' in Hag.
  eapply (call_core cs E E' R FULL model T ret _ k' _ regs' MR' HC Hfresh Hag Hms).
  - apply (regs_after_call E _ R regs' (nxt cs) rv (co_regs _ _ _ _ _ _ _ _ _ _ _ _ HC) Fsr Hkept).
    destruct rv as [e|]; [split; [exact Hrvv | exact Hrv] | exact I].
  - eapply know_ok_agree'; [exact Hag | exact Hkv | exact HK'].
  - intros R' FULL' model' HC' Hfs. apply (Hk E' R' FULL' model'); [| exact HC' | exact Hfs].
    split; [eapply w_env_agree_le; [exact Hag | exact Fle] | exact Hag].
Qed.

Definition ext_call2 (E : env) (nx : nat) (R' : bvmap 5 word) (vals : list word) : env :=
  ext_list (ext_call E nx R') (nx + NCS) vals.

Lemma ext_call2_agree : forall E nx R' vals, env_agree nx E (ext_call2 E nx R' vals).
Proof.
  intros E nx R' vals. unfold ext_call2.
  destruct (ext_call_agree E nx R') as [H1 H2]. destruct (ext_list_agree (ext_call E nx R') (nx + NCS) vals) as [H3 H4].
  split; [|rewrite H2; exact H4]. intros n Hn. rewrite H1 by exact Hn. apply H3. lia.
Qed.

Lemma ext_call2_agree16 : forall E nx R' vals, env_agree (nx + NCS) (ext_call E nx R') (ext_call2 E nx R' vals).
Proof. intros. unfold ext_call2. apply ext_list_agree. Qed.

Lemma ext_call2_at : forall E nx R' vals i, (i < length vals)%nat ->
  ev (ext_call2 E nx R' vals) (nx + NCS + i) = nth i vals (Z_to_bv 64 0).
Proof. intros. unfold ext_call2. apply ext_list_at. assumption. Qed.

Lemma call_node_sound2 : forall cs cs' E R FULL model T (ret : Z) rv k' extra vals regs' MR',
  CSOK E cs R FULL model ->
  after_call2 nx0 cs ret rv k' extra = Some cs' ->
  msteps SEGS (mkst R (Z_to_bv 64 (pc cs)) (MR E cs model FULL) (seg_rom SEGS))
              (mkst regs' (Z_to_bv 64 ret) MR' (seg_rom SEGS)) ->
  kept_ok R regs' ->
  match rv with Some e => getr regs' (Z_to_bv 5 10) = edenot E e | None => True end ->
  know_ok SEGS (ext_call2 E (nxt cs) regs' vals) MR' k' ->
  (forall E' R' FULL' model',
      env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> CSOK E' cs' R' FULL' model' -> m_fs model' = m_fs model ->
      srealizes (SEGS ++ VSEGS) (cfg R' (pc cs') FULL' model') T) ->
  srealizes (SEGS ++ VSEGS) (cfg R (pc cs) FULL model) T.
Proof.
  intros cs cs' E R FULL model T ret rv k' extra vals regs' MR' HC Hac Hms Hkept Hrv HK' Hk.
  unfold after_call2 in Hac.
  match type of Hac with context [if ?c then _ else _] => destruct c eqn:Hc; [|discriminate] end.
  apply andb_prop in Hc as [Hc Hrvv]. apply andb_prop in Hc as [Hfresh Hkv].
  injection Hac as <-.
  destruct (w_fresh_ok_parts cs Hfresh) as (Fsr & Fkn & Fmaps & Fallow & Fbrk & Ffd & Fle).
  set (E' := ext_call2 E (nxt cs) regs' vals).
  pose proof (ext_call2_agree E (nxt cs) regs' vals) as Hag. fold E' in Hag.
  set (sr1 := sr_fresh (s_regs (a_ss cs)) caller_saved (nxt cs)).
  assert (Hsf : AP.sr_vars_lt (nxt cs + NCS) sr1 = true).
  { subst sr1. apply sr_vars_lt_fresh; [eapply sr_vars_lt_mono; [exact Fsr | lia] | ].
    unfold caller_saved, NCS. cbn [length]. lia. }
  assert (HR2 : regs_ok E' (match rv with Some e => sr_upd sr1 10 e | None => sr1 end) regs').
  { eapply (regs_ok_agree' (nxt cs + NCS)); [apply ext_call2_agree16 | |].
    - destruct rv as [e|]; [|exact Hsf]. apply sr_vars_lt_upd; [exact Hsf|]. eapply expr_vars_lt_mono; [exact Hrvv | unfold nxt, NCS; lia].
    - subst sr1. apply (regs_after_call E _ R regs' (nxt cs) rv (co_regs _ _ _ _ _ _ _ _ _ _ _ _ HC) Fsr Hkept).
      destruct rv as [e|]; [split; [exact Hrvv | exact Hrv] | exact I]. }
  eapply (call_core cs E E' R FULL model T ret _ k' _ regs' MR' HC Hfresh Hag Hms HR2 HK').
  intros R' FULL' model' HC' Hfs. apply (Hk E' R' FULL' model'); [| exact HC' | exact Hfs].
  split; [eapply w_env_agree_le; [exact Hag | exact Fle] | exact Hag].
Qed.

Lemma ret_lit_sound : forall E cs R FULL model r,
  CSOK E cs R FULL model -> ret_lit cs = Some r ->
  getr R (Z_to_bv 5 1) = Z_to_bv 64 r /\ ret_ok (Z_to_bv 64 r) /\ 0 <= r < two64.
Proof.
  intros E cs R FULL model r HC H. unfold ret_lit in H.
  destruct (reg cs 1) as [z| | | | | | |] eqn:Hr; try discriminate.
  destruct (Z.eqb (z mod 2) 0 && Z.ltb z two64 && Z.leb 0 z)%bool eqn:Hc; [|discriminate]. injection H as <-.
  apply andb_prop in Hc as [Hc H0]. apply andb_prop in Hc as [He Hlt].
  apply Z.eqb_eq in He. apply Z.ltb_lt in Hlt. apply Z.leb_le in H0.
  pose proof (w_reg_sound E cs R FULL model 1 HC ltac:(lia)) as R1.
  rewrite Hr in R1. cbn [edenot] in R1.
  split; [exact R1|]. split; [| lia]. apply ret_ok_even. rewrite u64_lit by (unfold two64 in Hlt; lia). exact He.
Qed.

Lemma split_lit_vars : forall e b k m, split_lit e = (b, k) -> AP.expr_vars_lt m e = true -> AP.expr_vars_lt m b = true.
Proof.
  intros e b k m H Hv. unfold split_lit in H.
  destruct e; try (injection H as <- <-; first [exact Hv | reflexivity]).
  lazymatch type of H with (match ?o with _ => _ end) = _ => destruct o end; try (injection H as <- <-; exact Hv).
  lazymatch type of H with (match ?y with _ => _ end) = _ => destruct y end; try (injection H as <- <-; exact Hv).
  injection H as <- <-. cbn [AP.expr_vars_lt] in Hv. apply andb_prop in Hv as [Hv _]. exact Hv.
Qed.

Lemma nth_map_seq : forall {T} (f : nat -> T) W i d, (i < W)%nat -> nth i (map f (seq 0 W)) d = f i.
Proof.
  intros T f W i d Hi. rewrite (nth_indep _ d (f 0%nat)) by (rewrite length_map, length_seq; exact Hi).
  rewrite map_nth. rewrite seq_nth by exact Hi. reflexivity.
Qed.

Lemma nth_repeat_lt : forall {T} (a d : T) m j, (j < m)%nat -> nth j (repeat a m) d = a.
Proof. intros T a d m. induction m as [|m IH]; intros j Hj; [lia|]. destruct j; [reflexivity|]. cbn. apply IH. lia. Qed.

Lemma k0_sound : forall E M k db dk ne dst k0,
  know_ok SEGS E M k ->
  (if off_image_x A k db dk ne then Some k
   else match dst, ne with ELit d, ELit n => Some (kimg_cut k (d mod two64) n) | _, _ => None end) = Some k0 ->
  know_ok SEGS E M k0.
Proof.
  intros E M k db dk ne dst k0 HK H.
  destruct (off_image_x A k db dk ne); [injection H as <-; exact HK|].
  destruct dst; try discriminate. destruct ne; try discriminate. injection H as <-.
  apply kimg_cut_sound. exact HK.
Qed.

Lemma wbytes_fill_at : forall M (s : word) b n i,
  bv_unsigned s + n <= 2 ^ 64 -> 0 <= i < n ->
  wbytes M s (repeat b (Z.to_nat n)) (Z_to_bv 64 (bv_unsigned s + i)) = Some b.
Proof.
  intros M s b n i Hnw Hi.
  replace i with (Z.of_nat (Z.to_nat i)) by lia.
  rewrite wbytes_nth by (rewrite repeat_length; lia). f_equal. apply nth_repeat_lt. lia.
Qed.

Lemma Z_to_bv8_mod : forall c, Z_to_bv 8 (c mod 256) = Z_to_bv 8 c.
Proof.
  intros c. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
  apply Z.mod_mod. lia.
Qed.

Lemma summary_fill_sound : forall entry cmax,
  fill_spec SEGS entry cmax ->
  node1_stmt SEGS VSEGS A nx0 LIMIT SINV argH FS0 always (fun cs => summary_fill A nx0 cs entry cmax).
Proof.
  intros entry cmax SUM cs cs' E R FULL model T HC _ Hn Hk.
  pose proof HC as HKN. apply co_know in HKN.
  set (M := MR E cs model FULL) in *.
  rewrite summary_fill_eq in Hn.   unfold summary_fill_ref in Hn.
  destruct (Z.eqb (pc cs) entry) eqn:Hpc; [|discriminate]. cbn [negb] in Hn. apply Z.eqb_eq in Hpc.
  destruct (ret_lit cs) as [ret|] eqn:Hret; [|discriminate].
  destruct (reg_lit cs 11) as [c|] eqn:H11; [|discriminate].
  destruct (Z.ltb c cmax) eqn:Hcm; [|discriminate]. cbn [negb] in Hn. apply Z.ltb_lt in Hcm.
  destruct (split_lit (reg cs 10)) as [db dk] eqn:Hspl.
  destruct (xlo (kn cs) (reg cs 12)) as [nlo|] eqn:Hnlo; [|discriminate].
  destruct (xhi (kn cs) (reg cs 12)) as [nhi|] eqn:Hnhi; [|discriminate].
  destruct (xhi (kn cs) (reg cs 10)) as [dhi|] eqn:Hdhi; [|discriminate].
  match type of Hn with (if ?c then _ else _) = _ => destruct c eqn:Hcond; [|discriminate] end.
  apply andb_prop in Hcond as [Hcond Hb]. apply andb_prop in Hcond as [Hn0 Hn40].
  apply Z.leb_le in Hn0. apply Z.leb_le in Hn40. apply Z.ltb_lt in Hb. unfold two64 in Hb.

  destruct (ret_lit_sound E cs R FULL model ret HC Hret) as (R1 & Hrok & Hretr).
  destruct (w_reg_lit_sound E cs R FULL model 11 c HC ltac:(lia) H11) as [R11 Hc].
  pose proof (w_reg_sound E cs R FULL model 10 HC ltac:(lia)) as R10.
  pose proof (w_reg_sound E cs R FULL model 12 HC ltac:(lia)) as R12.
  pose proof (xlo_sound SEGS E M (kn cs) _ _ HKN Hnlo) as Hnlo'.
  pose proof (xhi_sound SEGS E M (kn cs) _ _ HKN Hnhi) as Hnhi'.
  pose proof (xhi_sound SEGS E M (kn cs) _ _ HKN Hdhi) as Hdhi'.
  set (s := edenot E (reg cs 10)) in *. set (nw := edenot E (reg cs 12)) in *. set (n := bv_unsigned nw) in *.
  pose proof (u64_range nw) as Hnr. fold n in Hnr.
  assert (Hnwn : Z_to_bv 64 n = nw) by (apply Z_to_bv_bv_unsigned).
  pose proof (w_split_lit_denot E (reg cs 10) db dk Hspl) as Hsd. fold s in Hsd.
  assert (Hse : Z_to_bv 64 (estart E (SA db dk)) = s) by (rewrite Hsd; reflexivity).
  assert (Hlen : elenZ E (reg cs 12) = n) by reflexivity.

  assert (FIN : forall k',
     store_ok SEGS M s (Z.to_nat n) = true ->
     know_ok SEGS E (wbytes M s (repeat (Z_to_bv 8 c) (Z.to_nat n))) k' ->
     after_call nx0 cs ret (Some (reg cs 10)) k' = Some cs' ->
     srealizes (SEGS ++ VSEGS) (cfg R (pc cs) FULL model) T).
  { intros k' Hst HK' Hac.
    destruct (SUM M s (Z_to_bv 64 c) n R (Z_to_bv 64 ret) ltac:(lia) ltac:(lia) Hst
                 ltac:(rewrite u64_lit by (unfold two64 in Hc; lia); lia) Hrok R1 R10 R11 ltac:(rewrite Hnwn; exact R12))
      as (regs' & Hms & Hkept & Ha0).
    rewrite (u64_lit c) in Hms by (unfold two64 in Hc; lia).
    eapply (call_node_sound cs cs' E R FULL model T ret (Some (reg cs 10)) k' regs' _ HC Hac).
    - rewrite Hpc. exact Hms.
    - exact Hkept.
    - exact Ha0.
    - exact HK'.
    - exact Hk. }
  assert (ST0 : n = 0 -> store_ok SEGS M s (Z.to_nat n) = true) by (intros ->; reflexivity).
  assert (WB0 : n = 0 -> wbytes M s (repeat (Z_to_bv 8 c) (Z.to_nat n)) = M) by (intros ->; reflexivity).

  destruct (Z.eqb nhi 0) eqn:Hnhi0.
  { apply Z.eqb_eq in Hnhi0. assert (Hz : n = 0) by lia.
    apply (FIN (kn cs)); [exact (ST0 Hz) | rewrite (WB0 Hz); exact HKN | exact Hn]. }

  match type of Hn with (if ?c then _ else _) = _ => destruct c eqn:Hzb end.
  { apply andb_prop in Hzb as [Hzb Hwr]. apply andb_prop in Hzb as [Hc8 Hkz]. apply Z.eqb_eq in Hc8.
    destruct (kwritable_x_sound SEGS E M (kn cs) (kn cs) db dk (reg cs 12) HKN HKN Hwr) as (Wst & Wlo & Whi).
    destruct (kzero_x_sound SEGS E M (kn cs) (kn cs) db dk (reg cs 12) HKN HKN Hkz) as (Zb & _ & _).
    rewrite Hse, Hlen in *.
    apply (FIN (kn cs)); [apply Wst; lia | | exact Hn].
    destruct (Z.eq_dec n 0) as [Hz|Hnz]; [rewrite (WB0 Hz); exact HKN|].
    assert (Hus : bv_unsigned s = estart E (SA db dk)) by (rewrite <- Hse; apply u64_lit; lia).
    rewrite wbytes_same; [exact HKN | rewrite repeat_length; lia |].
    intros j Hj. rewrite repeat_length in Hj. rewrite nth_repeat_lt by exact Hj.
    rewrite Hus. rewrite Zb by lia. rewrite <- (Z_to_bv8_mod c), Hc8. reflexivity. }
  clear Hzb.

  match type of Hn with (match ?o with _ => _ end) = _ => destruct o as [k0|] eqn:Hk0; [|discriminate] end.
  pose proof (k0_sound E M (kn cs) db dk (reg cs 12) (reg cs 10) k0 HKN Hk0) as HK0.
  destruct (kwritable_x (kn cs) (kn cs) db dk (reg cs 12)) eqn:Hwr; [|discriminate].
  destruct (kwritable_x_sound SEGS E M (kn cs) (kn cs) db dk (reg cs 12) HKN HKN Hwr) as (Wst & Wlo & Whi).
  rewrite Hse, Hlen in *.
  eapply FIN; [apply Wst; lia | | exact Hn].
  set (M' := wbytes M s (repeat (Z_to_bv 8 c) (Z.to_nat n))).
  assert (HK1 : know_ok SEGS E M' (kn_havoc k0 db dk (reg cs 12))).
  { eapply w_know_ok_havoc; [exact HK0 | | apply wbytes_grows].
    intros x Hx. rewrite Hlen in Hx. destruct (Z.eq_dec n 0) as [Hz|Hnz]; [subst M'; rewrite (WB0 Hz); reflexivity|].
    assert (Hus : bv_unsigned s = estart E (SA db dk)) by (rewrite <- Hse; apply u64_lit; lia).
    subst M'. apply wbytes_out; rewrite repeat_length; lia. }
  destruct (Z.ltb 0 nlo) eqn:Hpos; [|exact HK1]. apply Z.ltb_lt in Hpos.
  assert (Hus : bv_unsigned s = estart E (SA db dk)) by (rewrite <- Hse; apply u64_lit; lia).
  assert (FILL : forall i, 0 <= i < n -> M' (Z_to_bv 64 (estart E (SA db dk) + i)) = Some (Z_to_bv 8 c)).
  { intros i Hi. subst M'. rewrite <- Hus. apply wbytes_fill_at; lia. }
  constructor; [|exact HK1].
  destruct (Z.eqb (c mod 256) 0) eqn:Hc8; cbn [kentry_ok]; rewrite Hlen.
  - apply Z.eqb_eq in Hc8. split; [unfold flat; lia|]. intros i Hi. rewrite (FILL i Hi). rewrite <- (Z_to_bv8_mod c), Hc8. reflexivity.
  - split; [unfold flat; lia|]. intros i Hi. rewrite (FILL i Hi). rewrite Z_to_bv8_mod. reflexivity.
Qed.

Lemma store_ok_sub : forall M (a : word) n (b : word) m,
  bv_unsigned a + Z.of_nat n <= 2 ^ 64 ->
  store_ok SEGS M a n = true ->
  bv_unsigned a <= bv_unsigned b -> bv_unsigned b + Z.of_nat m <= bv_unsigned a + Z.of_nat n ->
  store_ok SEGS M b m = true.
Proof.
  intros M a n b m Hnw Hst Hlo Hhi. apply store_ok_of_all; [lia|].
  intros x Hx. eapply (store_ok_all SEGS M n a Hnw Hst). lia.
Qed.

Lemma summary_miz_sound :
  miz_spec SEGS (x_memiszero A) ->
  node1_stmt SEGS VSEGS A nx0 LIMIT SINV argH FS0 always (fun cs => summary_miz A nx0 cs).
Proof.
  intros SUM cs cs' E R FULL model T HC _ Hn Hk.
  pose proof HC as HKN. apply co_know in HKN.
  set (M := MR E cs model FULL) in *.
  rewrite summary_miz_eq in Hn.   unfold summary_miz_ref in Hn.
  destruct (Z.eqb (pc cs) (x_memiszero A)) eqn:Hpc; [|discriminate]. cbn [negb] in Hn. apply Z.eqb_eq in Hpc.
  destruct (ret_lit cs) as [ret|] eqn:Hret; [|discriminate].
  destruct (split_lit (reg cs 10)) as [bb bk] eqn:Hsb.
  destruct (split_lit (eaddz (reg cs 2) (-16))) as [qb qk] eqn:Hsq.
  destruct (xlo (kn cs) (reg cs 11)) as [nlo|] eqn:Hnlo; [|discriminate].
  destruct (xhi (kn cs) (reg cs 11)) as [nhi|] eqn:Hnhi; [|discriminate].
  destruct (xhi (kn cs) (reg cs 10)) as [bhi|] eqn:Hbhi; [|discriminate].
  destruct (xlo (kn cs) (reg cs 2)) as [splo|] eqn:Hsplo; [|discriminate].
  destruct (xhi (kn cs) (reg cs 2)) as [sphi|] eqn:Hsphi; [|discriminate].
  match type of Hn with (if ?c then _ else _) = _ => destruct c eqn:Hcond; [|discriminate] end.
  apply andb_prop in Hcond as [Hcond Hkz]. apply andb_prop in Hcond as [Hcond Hap].
  apply andb_prop in Hcond as [Hcond Hwr]. apply andb_prop in Hcond as [Hcond Hsphi'].
  apply andb_prop in Hcond as [Hcond Hsplo']. apply andb_prop in Hcond as [Hcond Hb8].
  apply andb_prop in Hcond as [Hn0 Hn40].
  apply Z.leb_le in Hn0. apply Z.leb_le in Hn40. apply Z.leb_le in Hb8. apply Z.leb_le in Hsplo'. apply Z.ltb_lt in Hsphi'.
  unfold two64 in Hb8, Hsphi'.

  destruct (ret_lit_sound E cs R FULL model ret HC Hret) as (R1 & Hrok & Hretr).
  pose proof (w_reg_sound E cs R FULL model 2 HC ltac:(lia)) as R2.
  pose proof (w_reg_sound E cs R FULL model 10 HC ltac:(lia)) as R10.
  pose proof (w_reg_sound E cs R FULL model 11 HC ltac:(lia)) as R11.
  pose proof (xlo_sound SEGS E M (kn cs) _ _ HKN Hnlo) as Hnlo2.
  pose proof (xhi_sound SEGS E M (kn cs) _ _ HKN Hnhi) as Hnhi2.
  pose proof (xhi_sound SEGS E M (kn cs) _ _ HKN Hbhi) as Hbhi2.
  pose proof (xlo_sound SEGS E M (kn cs) _ _ HKN Hsplo) as Hsplo2.
  pose proof (xhi_sound SEGS E M (kn cs) _ _ HKN Hsphi) as Hsphi2.
  set (beg := edenot E (reg cs 10)) in *. set (spw := edenot E (reg cs 2)) in *.
  set (nw := edenot E (reg cs 11)) in *. set (N := bv_unsigned nw) in *.
  pose proof (u64_range nw) as Hnr. fold N in Hnr. pose proof (u64_range beg) as Hbr. pose proof (u64_range spw) as Hsr.
  assert (HnwN : Z_to_bv 64 N = nw) by (apply Z_to_bv_bv_unsigned).
  assert (HlenN : elenZ E (reg cs 11) = N) by reflexivity.

  pose proof (w_split_lit_denot E _ qb qk Hsq) as Hq.
  unfold eaddz in Hq. rewrite mkAlu_denot, alu_add in Hq. cbn [edenot] in Hq. fold spw in Hq. unfold v_add in Hq.
  destruct (kwritable_sound SEGS E M (kn cs) (kn cs) qb qk 16 HKN HKN Hwr ltac:(lia)) as (Qst & Qlo & Qhi).
  set (Q := estart E (SA qb qk)) in *.
  assert (HQ : Q = bv_unsigned spw - 16).
  { apply (f_equal bv_unsigned) in Hq. rewrite !u_lit64 in Hq. unfold two64 in Hq.
    change (estart E (SA qb qk)) with Q in Hq.
    rewrite (Z.mod_small Q) in Hq by lia.
    rewrite <- Hq.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
  assert (Hstk : store_ok SEGS M (Z_to_bv 64 (bv_unsigned spw - 8)) 8 = true).
  { apply (store_ok_sub M (Z_to_bv 64 Q) 16); rewrite ?u64_lit by lia; try lia. exact Qst. }

  pose proof (w_split_lit_denot E (reg cs 10) bb bk Hsb) as Hbeg. fold beg in Hbeg.
  destruct (kzero_x_sound SEGS E M (kn cs) (kn cs) bb bk (reg cs 11) HKN HKN Hkz) as (Zb & Blo & Bhi).
  rewrite HlenN in Zb, Bhi.
  pose proof (ranges_apart_x_sound SEGS E M (kn cs) qb qk (ELit 16) bb bk (reg cs 11) HKN Hap) as Hapart.
  rewrite HlenN in Hapart. change (estart E (SA qb qk)) with Q in Hapart.
  replace (elenZ E (ELit 16)) with 16 in Hapart by (unfold elenZ; cbn [edenot]; rewrite u64_lit by lia; reflexivity).
  set (B := estart E (SA bb bk)) in *.
  assert (HuB : bv_unsigned beg = B \/ (B = 2 ^ 64 /\ bv_unsigned beg = 0)).
  { destruct (Z.eq_dec B (2 ^ 64)) as [HB|HB].
    - right. split; [exact HB|]. rewrite Hbeg. change (bv_unsigned (edenot E bb) + bk) with B. rewrite HB. reflexivity.
    - left. rewrite Hbeg. apply u64_lit. lia. }
  assert (Hdisj : bv_unsigned beg + N <= bv_unsigned spw - 8 \/ bv_unsigned spw <= bv_unsigned beg) by lia.
  assert (Hz : forall a : word, bv_unsigned beg <= bv_unsigned a < bv_unsigned beg + N ->
                 rdn SEGS M a 1 = Some [Z_to_bv 8 0]).
  { intros a Ha. apply rdn1_overlay.
    destruct HuB as [HuB|[HB Hu0]]; [|lia].
    replace a with (Z_to_bv 64 (B + (bv_unsigned a - B))) by (rewrite <- (Z_to_bv_bv_unsigned 64 a) at 2; f_equal; lia).
    apply Zb. lia. }
  destruct (SUM M beg spw N R (Z_to_bv 64 ret) ltac:(lia) ltac:(lia) ltac:(lia) Hstk Hdisj Hz Hrok R1 R2 R10
               ltac:(rewrite HnwN; exact R11)) as (regs' & Hms & Hkept & Ha0).
  eapply (call_node_sound cs cs' E R FULL model T ret (Some (ELit 1)) _ regs' _ HC Hn).
  - rewrite Hpc. exact Hms.
  - exact Hkept.
  - exact Ha0.
  - eapply w_know_ok_havoc; [exact HKN | | apply wbytes_grows].
    intros x Hx. change (estart E (SA qb qk)) with Q in Hx.
    replace (elenZ E (ELit 16)) with 16 in Hx by (unfold elenZ; cbn [edenot]; rewrite u64_lit by lia; reflexivity).
    apply wbytes_out; rewrite length_N_to_le_bytes, u64_lit by lia; lia.
  - exact Hk.
Qed.

Lemma summary_copy_sound : forall entry,
  copy_spec SEGS entry ->
  node1_stmt SEGS VSEGS A nx0 LIMIT SINV argH FS0 always (fun cs => summary_copy SEGS A nx0 cs entry).
Proof.
  intros entry SUM cs cs' E R FULL model T HC _ Hn Hk.
  pose proof HC as HKN. apply co_know in HKN.
  set (M := MR E cs model FULL) in *.
  rewrite summary_copy_eq in Hn.   unfold summary_copy_ref in Hn.
  destruct (Z.eqb (pc cs) entry) eqn:Hpc; [|discriminate]. cbn [negb] in Hn. apply Z.eqb_eq in Hpc.
  destruct (ret_lit cs) as [ret|] eqn:Hret; [|discriminate].
  pose proof (w_reg_sound E cs R FULL model 12 HC ltac:(lia)) as R12.
  remember (reg cs 12) as ne eqn:Hne.
  destruct (split_lit (reg cs 10)) as [db dk] eqn:Hspd.
  destruct (split_lit (reg cs 11)) as [sb sk] eqn:Hsps.
  destruct (xlo (kn cs) ne) as [nlo|] eqn:Hnlo; [|discriminate].
  destruct (xhi (kn cs) ne) as [nhi|] eqn:Hnhi; [|discriminate].
  destruct (xhi (kn cs) (reg cs 10)) as [dhi|] eqn:Hdhi; [|discriminate].
  destruct (xhi (kn cs) (reg cs 11)) as [shi|] eqn:Hshi; [|discriminate].
  match type of Hn with (if ?c then _ else _) = _ => destruct c eqn:Hcond; [|discriminate] end.
  apply andb_prop in Hcond as [Hcond Hb2]. apply andb_prop in Hcond as [Hcond Hb1]. apply andb_prop in Hcond as [Hn0 Hn40].
  apply Z.leb_le in Hn0. apply Z.leb_le in Hn40. apply Z.ltb_lt in Hb1. apply Z.ltb_lt in Hb2. unfold two64 in Hb1, Hb2.

  destruct (ret_lit_sound E cs R FULL model ret HC Hret) as (R1 & Hrok & Hretr).
  pose proof (w_reg_sound E cs R FULL model 10 HC ltac:(lia)) as R10.
  pose proof (w_reg_sound E cs R FULL model 11 HC ltac:(lia)) as R11.
  pose proof (xlo_sound SEGS E M (kn cs) _ _ HKN Hnlo) as Hnlo2.
  pose proof (xhi_sound SEGS E M (kn cs) _ _ HKN Hnhi) as Hnhi2.
  pose proof (xhi_sound SEGS E M (kn cs) _ _ HKN Hdhi) as Hdhi2.
  pose proof (xhi_sound SEGS E M (kn cs) _ _ HKN Hshi) as Hshi2.
  set (s := edenot E (reg cs 10)) in *. set (sr := edenot E (reg cs 11)) in *.
  set (nw := edenot E ne) in *. set (n := bv_unsigned nw) in *.
  pose proof (u64_range nw) as Hnr. fold n in Hnr. pose proof (u64_range s) as Hsr0. pose proof (u64_range sr) as Hsr1.
  assert (Hnwn : Z_to_bv 64 n = nw) by (apply Z_to_bv_bv_unsigned).
  pose proof (w_split_lit_denot E (reg cs 10) db dk Hspd) as Hsd. fold s in Hsd.
  pose proof (w_split_lit_denot E (reg cs 11) sb sk Hsps) as Hss. fold sr in Hss.
  assert (Hse : Z_to_bv 64 (estart E (SA db dk)) = s) by (rewrite Hsd; reflexivity).
  assert (Hsre : Z_to_bv 64 (estart E (SA sb sk)) = sr) by (rewrite Hss; reflexivity).
  assert (Hlen : elenZ E ne = n) by reflexivity.

  assert (FIN : forall k' bs,
     length bs = Z.to_nat n ->
     rdn SEGS M sr (length bs) = Some bs ->
     store_ok SEGS M s (length bs) = true ->
     (bv_unsigned s + n <= bv_unsigned sr \/ bv_unsigned sr + n <= bv_unsigned s) ->
     know_ok SEGS E (wbytes M s bs) k' ->
     after_call nx0 cs ret (Some (reg cs 10)) k' = Some cs' ->
     srealizes (SEGS ++ VSEGS) (cfg R (pc cs) FULL model) T).
  { intros k' bs Hlbs Hrd Hst Hdisj HK' Hac.
    destruct (SUM M s sr n bs R (Z_to_bv 64 ret) ltac:(lia) Hlbs Hrd Hst Hdisj ltac:(lia) ltac:(lia) Hrok R1 R10 R11
                 ltac:(rewrite Hnwn; exact R12)) as (regs' & Hms & Hkept & Ha0).
    eapply (call_node_sound cs cs' E R FULL model T ret (Some (reg cs 10)) k' regs' _ HC Hac).
    - rewrite Hpc. exact Hms.
    - exact Hkept.
    - exact Ha0.
    - exact HK'.
    - exact Hk. }

  destruct (Z.eqb nhi 0) eqn:Hnhi0.
  { apply Z.eqb_eq in Hnhi0. assert (Hz : n = 0) by lia.
    apply (FIN (kn cs) []); [rewrite Hz; reflexivity | reflexivity | reflexivity | lia | cbn [wbytes]; exact HKN | exact Hn]. }
  match type of Hn with (match ?o with _ => _ end) = _ => destruct o as [k0|] eqn:Hk0; [|discriminate] end.
  pose proof (k0_sound E M (kn cs) db dk ne (reg cs 10) k0 HKN Hk0) as HK0.
  match type of Hn with (if ?c then _ else _) = _ => destruct c eqn:Hwa; [|discriminate] end.
  apply andb_prop in Hwa as [Hwr Hap].
  destruct (kwritable_x_sound SEGS E M (kn cs) (kn cs) db dk ne HKN HKN Hwr) as (Wst & Wlo & Whi).
  pose proof (ranges_apart_x_sound SEGS E M (kn cs) db dk ne sb sk ne HKN Hap) as Hapart.
  rewrite Hlen in *.
  set (D := estart E (SA db dk)) in *. set (S := estart E (SA sb sk)) in *.
  rewrite Hse in Wst.

  assert (HAVOC : forall bs, length bs = Z.to_nat n -> 0 < n ->
            know_ok SEGS E (wbytes M s bs) (kn_havoc k0 db dk ne)).
  { intros bs Hlbs Hpos.
    assert (Hus : bv_unsigned s = D) by (rewrite <- Hse; apply u64_lit; lia).
    eapply w_know_ok_havoc; [exact HK0 | | apply wbytes_grows].
    intros x Hx. rewrite Hlen in Hx. change (estart E (SA db dk)) with D in Hx.
    apply wbytes_out; rewrite Hlbs; lia. }

  assert (HusD : 0 < n -> 0 <= S -> S + n <= 2 ^ 64 -> bv_unsigned s = D /\ bv_unsigned sr = S).
  { intros Hpos Slo Shi. split; [rewrite <- Hse | rewrite <- Hsre]; apply u64_lit; lia. }

  assert (VARS : fresh_ok nx0 cs = true ->
            AP.kn_vars_lt (nxt cs) (kn cs) = true /\ AP.expr_vars_lt (nxt cs) db = true /\ AP.expr_vars_lt (nxt cs) ne = true
            /\ AP.sr_vars_lt (nxt cs) (s_regs (a_ss cs)) = true).
  { intros Hfresh. destruct (w_fresh_ok_parts cs Hfresh) as (Fsr & Fkn & _).
    split; [exact Fkn|]. split; [| split; [rewrite Hne; unfold reg; apply nth_sr_vars_lt'; [exact Fsr | lia] | exact Fsr]].
    eapply split_lit_vars; [exact Hspd|]. unfold reg. apply nth_sr_vars_lt'; [exact Fsr | lia]. }

  assert (GEN : kwritable_x (kn cs) (kn cs) sb sk ne = true -> flat_x (kn cs) sb sk ne = true ->
    forall (W : nat) (u : bool), 8 * Z.of_nat W <= n -> (u = true -> 0 < n) ->
    after_call2 nx0 cs ret (Some (reg cs 10))
      (map (fun i : nat => KWord (SA db (dk + 8 * Z.of_nat i)) 8 (EVar (nxt cs + NCS + i))) (seq 0 W)
       ++ kblob_prefix (kn cs) sb sk db dk nlo ++ (if u then KUnk (SA db dk) ne :: kn_havoc k0 db dk ne else kn_havoc k0 db dk ne)) W
      = Some cs' ->
    srealizes (SEGS ++ VSEGS) (cfg R (pc cs) FULL model) T).
  { intros Hswr Hsfl W u HW Hu Hac.
    destruct (kwritable_x_sound SEGS E M (kn cs) (kn cs) sb sk ne HKN HKN Hswr) as (SWst & Slo & Shi).
    destruct (w_flat_x_sound E M (kn cs) sb sk ne HKN Hsfl) as (_ & _ & Spos).
    rewrite Hlen in SWst, Shi. change (bv_unsigned (edenot E ne)) with n in Spos.
    change (estart E (SA sb sk)) with S in SWst, Slo, Shi. rewrite Hsre in SWst.
    destruct (HusD Spos Slo Shi) as [Hus Husr].
    destruct (store_ok_rdn (Z.to_nat n) M sr ltac:(lia) (SWst (Z.to_nat n) ltac:(lia))) as (bs & Hrd & Hlbs).
    assert (Hfresh : fresh_ok nx0 cs = true).
    { unfold after_call2 in Hac. destruct (fresh_ok nx0 cs); [reflexivity | cbn [andb] in Hac; discriminate]. }
    destruct (VARS Hfresh) as (Fkn & Fdb & Fne & Fsr).
    destruct (SUM M s sr n bs R (Z_to_bv 64 ret) ltac:(lia) Hlbs ltac:(rewrite Hlbs; exact Hrd)
                 ltac:(rewrite Hlbs; apply Wst; lia) ltac:(lia) ltac:(lia) ltac:(lia) Hrok R1 R10 R11
                 ltac:(rewrite Hnwn; exact R12)) as (regs' & Hms & Hkept & Ha0).
    set (vals := map (fun i : nat => Z_to_bv 64 (bytes_le_to_Z (firstn 8 (skipn (8 * i) bs)))) (seq 0 W)).
    eapply (call_node_sound2 cs cs' E R FULL model T ret (Some (reg cs 10)) _ W vals regs' (wbytes M s bs) HC Hac).
    - rewrite Hpc. exact Hms.
    - exact Hkept.
    - exact Ha0.
    - set (E2 := ext_call2 E (nxt cs) regs' vals).
      pose proof (ext_call2_agree E (nxt cs) regs' vals) as Hag2. fold E2 in Hag2.
      assert (Edb : edenot E2 db = edenot E db) by (symmetry; eapply edenot_agree'; [exact Hag2 | exact Fdb]).
      assert (Ene : edenot E2 ne = edenot E ne) by (symmetry; eapply edenot_agree'; [exact Hag2 | exact Fne]).
      assert (ED2 : estart E2 (SA db dk) = D) by (unfold estart; cbn [a_base a_off]; rewrite Edb; reflexivity).
      assert (EL2 : elenZ E2 ne = n) by (unfold elenZ; rewrite Ene; reflexivity).
      pose proof (rdn_wbytes_hit SEGS bs M s ltac:(rewrite Hlbs; lia)) as Hhit.
      apply Forall_app. split.
      +
        apply Forall_forall. intros K HinK. apply in_map_iff in HinK as (i & <- & Hini). apply in_seq in Hini.
        assert (EDi : estart E2 (SA db (dk + 8 * Z.of_nat i)) = D + 8 * Z.of_nat i).
        { unfold estart. cbn [a_base a_off]. rewrite Edb. change (estart E (SA db dk)) with (bv_unsigned (edenot E db) + dk) in *. unfold D. unfold estart. cbn [a_base a_off]. lia. }
        cbn [kentry_ok]. split; [lia|]. split; [unfold flat; rewrite EDi; lia|].
        rewrite adenot_SA, EDi. cbn [edenot]. unfold E2. rewrite ext_call2_at by (subst vals; rewrite length_map, length_seq; lia).
        subst vals. rewrite (nth_map_seq _ W i (Z_to_bv 64 0)) by lia.
        assert (Hpiece : length (firstn 8 (skipn (8 * i) bs)) = 8%nat) by (rewrite length_firstn, length_skipn; lia).
        rewrite (word_to_le_bytes_of_bytes_n 8 _ Hpiece) by lia.
        pose proof (rdn_skipn SEGS (wbytes M s bs) (length bs) s bs (8 * i) Hhit ltac:(lia)) as Sk.
        pose proof (rdn_firstn SEGS (wbytes M s bs) (length bs - 8 * i) _ _ 8 Sk ltac:(lia)) as Fi.
        replace (Z_to_bv 64 (D + 8 * Z.of_nat i)) with (s + nat_to_word (8 * i))%bv; [exact Fi|].
        apply bv_eq. unfold nat_to_word. rewrite bv_add_unsigned, !Z_to_bv_unsigned, !bv_wrap64_mod, Hus.
        rewrite (Z.mod_small (Z.of_nat (8 * i))) by lia. f_equal. lia.
      + apply Forall_app. split.
        {
          unfold kblob_prefix.
          destruct (List.find _ (kn cs)) as [K|] eqn:HF; [|constructor].
          apply find_some in HF as [HinK HKt].
          destruct K as [| |[kb ko] [n0| | | | | | |] j| | | | | | |]; try (now constructor).
          apply andb_prop in HKt as [HKt Hn0le]. apply andb_prop in HKt as [HKt Hn0pos]. apply andb_prop in HKt as [Hkb Hko].
          apply expr_eqb_eq in Hkb. apply Z.eqb_eq in Hko. apply Z.ltb_lt in Hn0pos. apply Z.leb_le in Hn0le. subst kb ko.
          pose proof (proj1 (Forall_forall _ _) HKN _ HinK) as HKB. cbn [kentry_ok] in HKB.
          assert (En0 : elenZ E (ELit n0) = n0) by (unfold elenZ; rewrite edenot_lit, u64_lit; lia).
          assert (En0' : elenZ E2 (ELit n0) = n0) by (unfold elenZ; rewrite edenot_lit, u64_lit; lia).
          rewrite En0 in HKB. destruct HKB as (Bflat & Blen & Bbytes).
          change (estart E (SA sb sk)) with S in Bflat, Bbytes.
          destruct Hag2 as [Hag2a Heb2].
          assert (HB : kentry_ok SEGS E2 (wbytes M s bs) (KBlob (SA db dk) (ELit n0) j));
            [| exact (Forall_cons _ _ _ HB (Forall_nil _)) ].
          cbn [kentry_ok]. rewrite En0', ED2, <- Heb2.
          refine (conj _ (conj Blen _)).
          - unfold flat. rewrite ED2. unfold flat in Bflat. pose proof (Wlo) as Wlo'. pose proof (Whi) as Whi'.
            change (estart E (SA db dk)) with D in Wlo', Whi'. lia.
          - intros i Hi. rewrite <- Hus.
            replace i with (Z.of_nat (Z.to_nat i)) by lia.
            rewrite (wbytes_nth bs M s (Z.to_nat i)) by (rewrite ?Hlbs; lia).
            f_equal.
            pose proof (rdn_nth SEGS M (Z.to_nat n) sr bs (Z.to_nat i) ltac:(lia) Hrd ltac:(lia)) as RB1.
            rewrite Husr in RB1. specialize (Bbytes (Z.of_nat (Z.to_nat i)) ltac:(lia)).
            cbn [rdn] in RB1. rewrite Bbytes in RB1. injection RB1 as RB1. rewrite ?Nat2Z.id in RB1 |- *. symmetry. exact RB1.
          }

        assert (HKN2 : know_ok SEGS E2 M (kn cs)) by (eapply know_ok_agree'; [exact Hag2 | exact Fkn | exact HKN]).
        pose proof (k0_sound E2 M (kn cs) db dk ne (reg cs 10) k0 HKN2 Hk0) as HK02.
        assert (HAV2 : know_ok SEGS E2 (wbytes M s bs) (kn_havoc k0 db dk ne)).
        { eapply w_know_ok_havoc; [exact HK02 | | apply wbytes_grows].
          intros x Hx. rewrite ED2, EL2 in Hx. apply wbytes_out; rewrite Hlbs; lia. }
        destruct u; [|exact HAV2].
        constructor; [|exact HAV2].

        apply know_ok_unk_intro_pt.
        * unfold flat. rewrite ED2, EL2. specialize (Hu eq_refl). lia.
        * intros i Hi. rewrite ED2. rewrite EL2 in Hi. rewrite <- Hus.
          replace i with (Z.of_nat (Z.to_nat i)) by lia.
          apply wbytes_defined; rewrite Hlbs; lia.
    - exact Hk. }

  assert (HSRC :
    (if (kwritable_x (kn cs) (kn cs) sb sk ne && flat_x (kn cs) sb sk ne)%bool
     then after_call2 nx0 cs ret (Some (reg cs 10))
            (map (fun i : nat => KWord (SA db (dk + 8 * Z.of_nat i)) 8 (EVar (nxt cs + NCS + i)))
                 (seq 0 (if (Z.eqb nlo nhi && Z.eqb (nhi mod 8) 0 && Z.leb nhi 256 && Z.ltb 0 nhi)%bool then Z.to_nat (nhi / 8) else 0%nat))
             ++ kblob_prefix (kn cs) sb sk db dk nlo ++ (if Z.ltb 0 nlo then KUnk (SA db dk) ne :: kn_havoc k0 db dk ne else kn_havoc k0 db dk ne))
            (if (Z.eqb nlo nhi && Z.eqb (nhi mod 8) 0 && Z.leb nhi 256 && Z.ltb 0 nhi)%bool then Z.to_nat (nhi / 8) else 0%nat)
     else None) = Some cs' ->
    srealizes (SEGS ++ VSEGS) (cfg R (pc cs) FULL model) T).
  { destruct (kwritable_x (kn cs) (kn cs) sb sk ne && flat_x (kn cs) sb sk ne)%bool eqn:Hsw; [|discriminate].
    apply andb_prop in Hsw as [Hswr Hsfl].
    assert (Hu : Z.ltb 0 nlo = true -> 0 < n) by (intros Hnlo0; apply Z.ltb_lt in Hnlo0; lia).
    destruct (Z.eqb nlo nhi && Z.eqb (nhi mod 8) 0 && Z.leb nhi 256 && Z.ltb 0 nhi)%bool eqn:HW.
    - apply andb_prop in HW as [HW Hp]. apply andb_prop in HW as [HW H256]. apply andb_prop in HW as [Heq Hm8].
      apply Z.eqb_eq in Heq. apply Z.eqb_eq in Hm8. apply Z.leb_le in H256. apply Z.ltb_lt in Hp.
      apply (GEN Hswr Hsfl); [|exact Hu].
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
      lia.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
    - apply (GEN Hswr Hsfl); [lia | exact Hu]. }

  match type of Hn with (if ?c then _ else _) = _ => destruct c eqn:Hzs end.
  { apply andb_prop in Hzs as [Hpos Hkz]. apply Z.ltb_lt in Hpos.
    destruct (kzero_x_sound SEGS E M (kn cs) (kn cs) sb sk ne HKN HKN Hkz) as (Zb & Slo & Shi).
    rewrite Hlen in Zb, Shi. change (estart E (SA sb sk)) with S in Zb, Shi, Slo.
    destruct (HusD ltac:(lia) Slo Shi) as [Hus Husr].
    apply (FIN (KZero (SA db dk) ne :: kn_havoc k0 db dk ne) (repeat (Z_to_bv 8 0) (Z.to_nat n)));
      [apply repeat_length | | | lia | | exact Hn].
    - rewrite repeat_length. apply rdn_overlay_all; [lia|]. intros i Hi. rewrite Husr. apply Zb. lia.
    - rewrite repeat_length. apply Wst. lia.
    - constructor; [| apply HAVOC; [apply repeat_length | lia]].
      cbn [kentry_ok]. rewrite Hlen. change (estart E (SA db dk)) with D. split; [unfold flat; lia|].
      intros i Hi. rewrite <- Hus. apply wbytes_fill_at; lia. }
  clear Hzs.

  destruct ne as [z| | | | | | |]; try exact (HSRC Hn).
  match type of Hn with (if ?c then _ else _) = _ => destruct c eqn:Hc3; [|exact (HSRC Hn)] end.
  apply andb_prop in Hc3 as [H2048 Hfl]. apply Z.leb_le in H2048.
  destruct (copy_facts SEGS (Z.to_nat nhi) (kn cs) sb sk db dk nhi) as [kc|] eqn:Hcf; [|exact (HSRC Hn)].
  assert (Hnn : n = nhi).
  { cbn [xhi] in Hnhi. injection Hnhi as <-. rewrite zlit64_eq. subst n nw. cbn [edenot]. apply u_lit64. }
  destruct (w_flat_x_sound E M (kn cs) sb sk (ELit z) HKN Hfl) as (Slo & Shi & Spos).
  change (estart E (SA sb sk)) with S in Slo, Shi. change (bv_unsigned (edenot E (ELit z))) with n in Shi, Spos.
  destruct (HusD Spos Slo Shi) as [Hus Husr].
  destruct (copy_facts_sound SEGS E M (kn cs) sb db (Z.to_nat nhi) sk dk nhi kc HKN Hcf ltac:(lia) ltac:(lia)
              ltac:(change (estart E (SA sb sk)) with S; lia) ltac:(change (estart E (SA sb sk)) with S; lia)
              ltac:(change (estart E (SA db dk)) with D; lia) ltac:(change (estart E (SA db dk)) with D; lia))
    as (bs & Hlbs & Hrd & HKC).
  change (estart E (SA sb sk)) with S in Hrd. change (estart E (SA db dk)) with D in HKC.
  rewrite <- Hnn in Hlbs, Hrd, HKC.
  apply (FIN (kc ++ kn_havoc k0 db dk (ELit z)) bs); [exact Hlbs | | | lia | | exact Hn].
  - rewrite Hlbs, <- Hsre. exact Hrd.
  - rewrite Hlbs. apply Wst. lia.
  - apply Forall_app. split.
    + apply HKC. rewrite <- Hus, Z_to_bv_bv_unsigned, <- Hlbs. apply rdn_wbytes_hit. rewrite Hlbs. lia.
    + apply HAVOC; [exact Hlbs | lia].
Qed.

Lemma img_cov_sound : forall E M k a b,
  know_ok SEGS E M k -> img_cov k a b = true -> forall i, a <= i < b -> M (Z_to_bv 64 i) = None.
Proof.
  intros E M k a b HK H i Hi. unfold img_cov in H. apply existsb_exists in H as [K [HinK HKb]].
  destruct K as [| | |lo hi| | | | | |]; try discriminate.
  apply andb_prop in HKb as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  pose proof (proj1 (Forall_forall _ _) HK _ HinK) as HK1. cbn [kentry_ok] in HK1. destruct HK1 as (_ & _ & HK1).
  apply HK1. lia.
Qed.

Lemma SEALED_BYTES_length : length SEALED_BYTES = 4095%nat.
Proof. reflexivity. Qed.

Lemma SEALED_W_bytes : word_to_le_bytes 8 (Z_to_bv 64 SEALED_W) = firstn 8 SEALED_BYTES.
Proof.
  replace SEALED_W with (bytes_le_to_Z (firstn 8 SEALED_BYTES)) by (vm_compute; reflexivity).
  apply word_to_le_bytes_of_bytes_n; reflexivity.
Qed.

Lemma SEALED_BYTES_nth_hi : forall j, (8 <= j < 4095)%nat -> nth j SEALED_BYTES (Z_to_bv 8 0) = Z_to_bv 8 0.
Proof.
  intros j Hj. unfold SEALED_BYTES. rewrite app_nth2 by (cbn; lia). cbn [length]. apply nth_repeat_lt. lia.
Qed.

Lemma summary_istrncpy_sound :
  istrncpy_spec SEGS (x_istrncpy A) (x_sealed A) ->
  node1_stmt SEGS VSEGS A nx0 LIMIT SINV argH FS0 always (fun cs => summary_istrncpy A nx0 cs).
Proof.
  ltac2:(KReplay.run1z (kr_t_AsanPlanSoundSums ()) [] "#/c\p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000p,4SEGSg001dS10p,1AO1g003JS11!s4%O3g004nS12Q12g006OS13g008!s'$_S14g009=S15g009bS16g00:GS17O1O1S18O1S19g00:lS1:Q14Q16!s%4!sR&;O1S1<!s2%=O1S1>O1S1?O1S1@O2S1AQ1@g00;OS1BQ!ss&<O1S1CO1S1DO1S1EpB1000S1Fg00<1S1Gg00<gg00>DS1H!ug&p,1Ap,3nx0p,5LIMITp,4SINVp,4argHp,3FS0f4f6f3f2f1O<g00?mS1Ig00@GS1Jg00@gS1Kf7!vO$BOS1LO3Q1IQ1BQ12!s;%oS1M!t9,f8!vj$D[S1NQ12f7O2O3Q13Q1AQ1FQ!tx$E=S1Og00EXS1P!s]&;f3O3Q1Pg00G;f=O1!s8%O2Q!uFU=!uF'Q!uA$HZg00IHS1Qf2O1Q1Qf:!x`&J;S1Rg00K^g00L;!t6+5VSEGSO3S1Sg00M:S1TQ1Sf5g00NbS1Uf?O1f4f3O5f:O3!wS%!s+/i206model'pB1120i215FULL!s5%1i222R!s2%2i232E!s2%3f3!ucT8f:f7f6f5!x'$P@!sdQ9f;f8!sf$0O=g00QiS1V!si&f9g00SUS1W!ss%!s^$!sX$6f7O6g00U9S1Xf;O1O4Q!sL1:f<f7f8O6Q!z`$VWS1Y!yI'Q!yD0=O3!s?,!ym+f0Q!yT%=O2O3i241opB0124f4g00W3!sg1S1Zg00Xc!s<1O6!sw-Q1Z!sx&<O2!xi$ZRS1[Q1Uf>O1Q!~s'O2Q!{[$ZoS1\Q1Jf0O2S1]!so$JQ!sV%?!sV0f0O3!sB$!sH-A!sH6!tX-J!|K-[IS1^f1!s2%gS1_!sJ&Bg00\IS1`!sR-\gS1afB!sE$Q!s@0^JS1bfCg00_mS1cQ!s%@g00`LS1d!#4/$eO1S1fO1S1gO1S1hO1S1iO1S1jO1S1k!sK%lO1S1mO2!tG1Q1bfD!sz$mO1S1n!v[$!sC,^g00`kS1oQ1[f1Q!#6h'2Q1[f0g00aIS1pQ15!s%C7O1!s$/S1q!s3/rO2S1sO2O1S1tQ!v_&g00agS1ug00bGS1v!vM1clS1wg00eTS1xfEQ1lO2!vt6g3S1yQ1XfGO1Q1xfG!sO$S1z!v#$g00hUS1{g00i5S1|!sg&!xP-{Q1|!tr%}g00j\S1~p,1AQ1XfHO1f2f1g00lCS20Q1rO1S21O5!zc$!s_%!sN&O2Q1vQ1}Q1xfH!tP%22!sM-g00mhS23Q1XfI!s5$oLS24!w$$olS25O2S26Q1r!#6J$_!tf-27Q!s%4i253dsti261di272n0i282opi291ai2:1bi2;2sxi2<2loi2=1ei2>2k0i2?1in01125000810126101273012812912:!s1D4012;12<12712=!s4&>12?127n010!s#$2000!|U/Q1o!s%/g011PS28g011mS29f1Q1rO2Q25O2g012JS2:g012gS2;!zT-S2<O2Q28Q29!s<+Q!z^&;O1S2=O1S2>O2S2?!sr$S2@O2S2Ag013ES2B!wG&!s,&f3f2Q21O!tC%4lS2Cf0!t#,2?O3S2D!sC$6OS2E!s]1Q20Q2;O!|D,!s7$>O1S2FO7!s\$8<S2G!#5D%If6!y$$vQ1xfI!{6%2g019bS2HQ1|g01:BS2Ig01;iS2Jf3f2O2Q1kQ20g01=OS2KO1O3Q!sT'?3S2LQ2Jf3Q29f2!u~$<O1S2MO2S2NO2Q20Q!}s06Q!}M02OO1S2P!tT$@ZS2Qf0!v0'4O3O3S2RO5!}d'!xH-100!s<'i2@1xn10112@00021112>!sE/A3dhi!sG2A00i2B2dbi2C2dkn20!sE'12112B12C!y^3!su'D1n!ss2D!t</E3src!sG2E!sG/F3ret!sG2F00S2S!t@3NQ12fAO2S2TO3Q1RQ1SQ!#?G$@Q1UfCO1f?f>O5f=O3S2Ui2G2HnpB112Gi2H3Hpc!s3$Hf1!#9m/@!#9m/S2VQ!#C31!#7E0Q1LO!uu+!#8$2a!#:c$!#8=2BQ!#8U8CQ!#8M3!#72'Q1uQ!#7$/Q1wQ1xfD!#6v7Q!#6q$FO1Q1xfF!{2&!#6N,!uC0}Q!#6R+G!#6R$Q!#6E5G!#6E-z!sC/!#66$HO1Q!#5z+!#5m6!#5/~!#5/E2AQ!#3g$HO!#8f&!#3g,Q2DO2Q!#3J$H!#3J>FO7O2Q!#3='H!#3='22O2Q!}IE!}D=!}=5!}1M!}+=!|}=!|v7W!|v8@O2S2XO3!yz$`Q1O!|B+f1f0O2!|3,`f2f1!#ID&S2Y!s;&1f0O3S2Z!s^,2f1!s^&S2[!sU%Q2[!sU&3f2!sj'g01B>!t4%f1!v-$!tm%12!s-%0i2I1mpB012I!s+$DS2\!tv&2Y!~B$I!s+$DS2]f0!~z&!~B+f2!u/'!s@3O3Q1afD!|j'O1Q1\!s1'f0O2S2^!~u'!sC$afE!s?$3!}B'!sB0G!sB'!#3O,!}i/f!#3/5IQ1mO2S2_!sA5JQ1nO2S2`!#35PK!#35%S2a!sz3yQ1XfMO1Q1xfM!#38%S2b!sG$!#3;AN!#3;<N!#BZ0N!t#$!#3B4O!#3B~!#3BQS2c!#3E@O!uQ%O!#3E;O!#3ECS2d!#3H+O!#?_-O!wA+e!#3R~!#3R~!#3R%!#3A%GO2S2f!#=91FQ1UfIO1fEfDO5fCO3S2g!#=3&J4Hret!s4$Jf1!|Y5HO!#4E$`!}<%h!|d>Q!|J4!|@M!|14!{s9!yD1!xF17Q!x4~!x4q!wr$H!#\U$bfJ!#@1,O1Q!#5@1bfK!sF$!#5C9bfM!sE-!#5FMO!#5'%i!#5'PP!#A:>RO1Q1xfR!#A:MS!#4}<S!#4}0S!#4}9T!#AA~!#AAoT!uN%T!#4z;T!#AAMTf<!#4w+T!w8'!{f~!{f&S2j!{ilMO2S2k!#4]1LQ1UfOO1fKfJO5fIO3S2l!#4]&K3H11!s3$K!#4\4bfN!|Y%!#4UAi!#Ju2oQ1[f2!#[7/s!{K%!{s&!ujO!uP$N!~;'P!#K-%!~;;Q!sF$!~;<S!sE-!~;>!uE67!#V$/m!uH3!~=:U!~=?WO!~=$W!~=NX!~==X!~=1X!~=:Y!~=~!~=qY!uN%Y!~=<Y!~=NYfA!~=,Y!#_+%n!~@~!~@/o!{TRSO2S2p!}~2RQ1UfUO1fQfPO5fOO3S2q!}~'L3H12!s3$L!}~7T!|D%!}~4!{N32m!#f%%rO2!}g1o!#Mq7T!}M%!|/$8!#f_12!sl&!t4$!#j_'!sQ$9!sQ23!sQ&!#ji1!sR$;!sR25!sR0!uB:f1O!}QDZ!}Q?\O!}Q$\!y?&r!}TI]!}T=]!}T1]!t#&s!}W5^!}W~!}Wq^!uQ%^!}W<^!}WN^fF!}W,^!#<n~!#<n2t!{A8YO2S2u!}:2XQ1Uf[O1fWfVO5fUO3S2v!}:'M3Hs!#`3$M!#_~+!{&$:!{&24!{&&S2w!#`0O!{/62n!{$:[!{$%[!#9SM\!z}=\!z}-2r!zs5]!zs~!zsq]!}F+!zs:]!zsN]fE!zs&2s!zl~!zl/x!zl8XO2S2yO3g01B^S2zQ1[f<!#@@/{Q1[f!wh$2S2|f1O3!#^H+2{!zE,JQ2|!s4$O2!#^i/=!{&0!sT,!#AQ$r!s;+!|<-YQ1U!yk$XfWO5fVO3f0!s\,?!sw=:!sw-2\Q2]f0fB!sU+!#^4+!s;-!sP->Q1r!$+y$!sJ$>!zT$g01CAS2}!|7$!x='!#;n3d!#Fn-!u@-bQ1UfeO1faf`O5f_O3!#GZ$pB012E!sk2c!#Q6%N!t:/O2O3Q!tM&r!tG5e!#=7-!tG-cQ1UffO1fbfaO5f`!tG&L!#ac$!u45n!tG,r!#=2$wQ1xfe!#;2'!#3I%O2S2~Q1\Q2~!#d1$IQ2~!sS&f!sS&!#<P$!#3z'!sH-h!sH0!#4j,!#4O1f!#4I8k!#4I$k!#;J$30!#4LHl!#4L<l!#<K0l!t#&1!#4V4m!#4V~!#4Vom!uQ%m!#4V;m!#4VMmfU!#<K+m!v=&!#<N~!#<N+!#4O%h!zL%!{A-gQ1UfjO1fffeO5fd!{A&Gi2N4Hsp!#QY$Nf1!z>330O1g01C_S33!sB%f1f0O4O!#QY=!z6%lO1Q31!z+I!w>/!z+2m!z+-3!#Mx5n!yz~!yzqn!uG%n!$:%$!yz6!s@,!yzEnfV!yz,n!yz&4O2!$#9$Q2IQ2Jf4f3O!$#]%Q!$#X-Q!$#S$4Q29f3Q2M!#D'$PO2Q2Qf0!tl'4O3O3!zoo!z[&k!z[%y!}-'3!#Ag&!#Va5y!vW'34!#Vf;!sJ$pO1Q1xfp!#B_%!#b/F!zRBrO1f8f7!zR7r!#5X0r!#US9s!zY~!zYSS35!z\As!uQ%sO1f9f8!ul$S36!z_1!sC,!z_9S3!zb0sf[!zb,s!zb&8!zb29f8!zb?9Q2!t@$!zb3!tr&!zb&S39!zetpO2S3:!#6E1oQ1U!y0$nfmO5flO3S3;!#6H&O4Hdhi!s4$O!#Un4!ze$q!ze%q!#N0'!#`z5!zV2!x#:!x,&8!$2O%rO2S3<Q25O2Q!$5p$@O2Q!x/,!w`$!vDW!v&$q!}i%!|02!yB/!|02s!#7\-8!|%5t!#7\~!#7\S}Q1\Q1}!#Bz&1}!ua4tO1f:f9!ua7t!~k1t!~k:u!uh~!uhS!#6G'!u<'!uj8vO1f<f;!uj7v!uj1v!uj:w!uj~!ujY!|x?f1!|wD!#N:%!|t2!#6?$x!v9%xO1f>f=!#=u%S3=!#6?-!sC,!#6?:>!#6?-xf`!#6?+x!#3:%S3?!#6?/>f=!#6?1S3@!#6B/>Q29f=!#6B-S3A!#6E$!tx&!#>%[!~|$vO2S3B!#6$1uQ1U!uf$tfsO5frO3S3C!#6$&P3Hk0!s3$Pf1!zEBwO1f=f<!zE7w!zE1w!zE:x!#3s~!#3sS!tl+f0O2O!#\|;!z4$3=Q2Cf!y;/?!u:$!y=5!y'+!xj+!xQ%1!xQJ!x7$w!#h/'!{`48!#9Y%D!{c9y!wW%y!$AA$!#FZ'C!#tF,!u2'!{p%!sP,!#Fj;1!#i@1!tb49!}D>z!t_%zO1f@f?!t_-3!t_:!sP,!t_;!#jN4!t`4;!t`>!zr&|O1fBfA!t`-5!t`:!sP,!t`A!yV7f1!y5,}fe!#3L+}!#?`'!#3I,CfB!#Bb>CQ29fBQ2MO2S3EO!#Be+6fCfB!ysK|O2S3F!#3+1{Q1Uf~O1fzfyO5fxO3S3G!#3+&Q5Hcond!s5$Q!#fc/!w?4:!w?>{!w?%{O1fAf@!w?-4!w?:!sP,!$6S;3H!#gq3!w6+|fd!w6,|!w67BfA!w6?BQ29fA!#Fr25!yM'!w3+!vu${O2S3IO3Q2z!v66<!v6>}!v6%}O1!x5'!v6&6!v63S3J!v9&!sS,!#:_:K!#cs03J!#bL-3K!#cs4!u&4=!u&>~!u&%~O1fDfC!u&-7!x:4!#e:-E!s[1!u29!#e%4|Q1Up+01@O1f{fzO5fy!#e+-!u04?!u0=p+0!t7$!s0+fFfE!u6-9!u6Dp+01BO1fGfF!u9B!xx/!tg%A!tgAC!tg+CO1fHfG!#@L'LQ2C!#xc,!$XV$3M!xR2L!xR0M!xR=!t\%B!t\AD!t\+DO1fIfH!vE'!v0/C!#k7,!td$!x+4!vN$!x/&EO1!w=$!x;%5f~!x57!tk%D!tkAF!tk+F!$1[$!tk9?!tk7!w^+!t8%F!t87S3N!t;,H!t;+HO1fMfL!t;$S3O!wF2N!wF0O!wF:!tD%G!uV8!u4/!tL'I!tL+IO1fNfM!#Ba%!w-6G!w-&J!w-%F!w:%5!x2%!w13!tV%I!tVLL!tV+L!$&n$!tV-!vq%!sx%K!sx2S3PQ2@!vI2P!t10@!s4$S3Q!vL2!sw%L!tq3!sa$3Q!ut3L!ut&O!ut%K!v$%!ut$I!ut1!s~%N!s~;2z!sH&P!sH,S3RQ2<!u<2R!u<0<!u<&S!u</!so%Q!t9-!t4%S!u43Q!u4&T!u4%P!u@%!u4$N!u4-!sv%S!sv7!$TW028!$TW,g01D?S3T!$T2$!$TY%3UQ3T!sK'!sZ'!$TS,3V!$TS%3VQ3Tf3f2!sa'g01D[!$TP>!$TK/3W!tj&3UpB!$TK,3Xf0Q29fV!uC$S3YQ25f2O3Q3TQ!s3$O2!uK4:!uK1E;S3Z!uK1[Q3Z!sK%S3\!s],!uN/]!uN']Q3Z!uN2EW!uNK!uK'[!uK/f0Q!$j=,f3O3Q3ZQ!$jP03^Q3WQ!ut%?Q25f:!uj%!$j?%g01F7p+01[p+01]p+01Zp+01Yp+0!}6%Ep+01Vp!~4$8!v;'@g01H1S3_!sW$g01INS3`Q19Q1p!$rk$2S3aO2Q3`Q1?!sm$O2S3b!{7$g01J4S3cQ3bO1Q1O!u'%!sK&Q3T!s0$!tl$!s$%!tC+Q!t>%[Q!t%1FO2S3d!|:%3cQ3d!s|2F!s|+F!s|+!{w3\!{w&_!{w%!v+$Z!{w%Y!{w+!tO']!tO2!$LF%!tL%!s;'I!#x\$!tV-I!tV+I!tV-!s\1J!s\4J!s\+J!s\&!u23`!u2&c!u2%!tq$^!u2%]!u2$!t//L!t/4M!t/+M!t/&g01KPS3ep+01dp+01f!t,$p+01bp+01aQ1m!yz+!tA$g01MLS3f!xL%N7S3gQ1!#~%$S3hQ3g!sX$c!s%^n!$yW0!s$=S3iO2S3j!vz&T!{v$!$ol$8!sF%kO2S3l!~W$k!sA$=O1S3!ty$nO2S3og01NOS3pQ3hQ3jQ3lQ3ng01O8S3qg01O]S3r!}D$gg01P<S3sQ3Tg01P\S3tQ1d!tA$\Q1`Q2;O2S3uQ1m!t:$!s:$!tN%vO<Q3qQ!so'Q!sj$Q3t!sQ&3vQ3iQ3m!sZ'!tl$wO<O6g01Q>!u,$!%3t'3x!s6$>O1S3yO2S3z!un&3xO2!~q&3y!xU$Q2;g01QfQ3x!s9$S3{!#4>&!#5&&|!sX'xO2S3}g01RCS3~g01R_!s]%!$eX$0000i2R2HapB012RS40Q3}Q3~!sf'!t$/!sF$1g01SCS42g01ScS43O1Q1{Q43O1g01TOS44Q1`!s3%mS45!s3'UKS46g01UoS47!s;'VZS48g01W9S49Q49g01WYS4:g01X9S4;Q!sQ&Q48Q!sG$Q!sB%]S4<Q1`g01YHS4=!wl+4>g01YkS4?Q!s<%!wn$4@O4g01ZRS4AO7Q!s}9Q!sx$Q4@Q!sc,mO2S4BO4Q4AO7O7g01[2!sb,:O2S4Cg01[Tf0f2!xT$JQ1L!#;c&g01\Ff0!$xP$LO3dg01]2!tz%f1O3O4S4Di2S4__ffpB212Si2T8__varmap!s8$Ti2U5__wit!s5$UQ3of0i2V7__arith!s<$Vi2W7__sat13!s7$Wi2X!s7&4!s7$XO4fqO:!#7'2!#3Y$9Q3sQ1mO1O2S4E!#5j&!#9v-4F!#5q%^Q3T!#GG,5O2O2S4G!#8,4dQ!sp$!s_$4G!#5C2e!#5C%h!#4$$d!tZ$!#5C$b!#7O3f!sq1!#5$$ip+01k!sj$p+01g!sO%1nQ1r!tM%3f!u#$!#4p$nO2S4H!s4$nQ3iO2S4I!#3a2!%>8$!%/++S4JO1S4KO2S4LQ3TQ4K!y#&MO2S4NQ3pQ4HQ4IQ4LQ4M!~f:d!|S$uQ1nQ4K!~f&!sz%O!#3B;!sQ$4O!#3B%!#37$Q3zQ3|Q40Q41Q42Q!},/Q!}$&Q!|{&Q46!{G9!{^@>!{^,!to%P!{^&!s^BP!s^$!|3,Q4CQ4D!{5%!{%%!zx&4Nf0!zm%!zb%!zW+u!zW5h!zW-n!zA%Q!zW,rO2S4R!zQ&!#Ab$!s9$S!z\$r!zV+T!zV5iQ!so$!sd$4T!zV3j!zV&m!zV%!y{$h!zV%g!zV4k!sq0g01]Qp+01np+020!sl$p+01l!sQ%!s-%i!zU1lO2S4U!s4$l!zU&V!zU6!#;8$4WO2S4X!zH$W!zH&YO2S4Z!zH$UQ4VQ4XQ4Y!zHClQ4W!zH'!sz$[!zH<!sQ$4[!zH~!zHC!to$\!zHI\!zHLZ!zH9O8!xO0m!zC-l!zC%]O2g01_IS4^!xZ$Q1x!x]$!#ab%O3g01`n!%Ca&+01op+01d!#Rd$21O1!sW&1!xk&_f!sG$efnO8Q3Zg01b\S4!{L$!t0%oQ4_O2O2foO2!s9%20!sj&2!#c#&1@g01cF!s~&!sB$3!t-&afxfwfvO5!uO&!sh%1Q4!#Fy'Q29Q!t?-21fx!t>$w!uF%Q2}!v/$!sQ72fy!sQ$!sW$S4bQ1@!v^'`Q1?g01eDS4c!t^%2Jfz!sV%!#it$i2Y1spB012Y!zK$@Q4bO2f1f0!%D=%!tC'!sg%2Q2Jfy!t9%O2f1!w0$!v[$23!}\$!w%&5!#h`$Q!v$+5!v$$f!}B$i!#tK+!sR1O!$'0$!#m8$!#tw%!%FX%!#tb'p+027!#te/!s8$!w/&d!#tk3p+028O!#tn~!#tn\o!#tn'!uc'1!uc58!uc48!#wM8p+029!u`Di2Z2k1!uf6D!ufYD!uf,Z!uf$D!uf=pO!%+Y$12P!#7k%}!uf56!uf%!s\,nO2S4eO3f!#Ts$P!s_'!v0-6!v0=7!xj~!xjEQ4eO3Q4d!t|$vQ!$C\&f0O1Q!$CV'~f}!$CV-!$4['p+02:O1f!v-'`!}-$3!uv/f!uk9<!uk~!ukF!x'-s!#}92!#rD&!tu$!#7<%NQ1vf!tx$!#rB+p+01Bp+01!#rH>!sK$Q29!sN$!#rN2t!si,!#rT3p+02;!ti$!#6B$;f4O2!#67,_!s;$Q4]!#xr%3Z!#6q$f1O2S4ff}!#J{%@f!#7f9>p!#X{$O2p!#Z&$!u~+!#6O0?!u<&G!sV&S4gO2S4hO2!$U&'!xY'9!xY8C!xYW!~Jl!xY/zO2S4iO3i2[3Hse!~F$[i2\3Hs!#yy$\i2]5Hdhi!%Z\$]i2^3R1!#R0$^pB21!%7j%!#z^$P!s+$O!s+$Nf0Q!$M'-20f0O1!|R-p+01@f~O4S4j!|X:;O1Q20f1!#3e'`fyO2S4k!w,,!|X;4f!#f0&!w+%!uk-tO2S4l!{I==p!#M~$!$^t$0f3!tM$!{N2C!zh$O2S4m!{Q@C!{Q&B!{Q3u!sl,!{Q+S4n!{T/<O2S4o!{W+<Q20f4!v&%!{\1<!{\+S4p!{_$ff~O2S4q!{XA?!{,$!{X'!{a$O3S4r!{[6@!uF&H!sY+S4s!{X%S4tf6pB012[!s+$\!s+$]!s+$!y:+0!y:$0!y:$0!y:$012Ni2_1z!s1$_!#6^$r!yG+g01hdS4u!yL&!y:@4u!y:&!y0-27Q!xSL4u!xS&!wF$!w904u!w9,4pQ4qQ4rQ4tQ1Y!t3&1}!$;],p-0f0g01jIS4vQ3~!$8M$40002!#<O%S4w!uf$=S4xg01jfS4y!z[/{O2f6O6Q4vg01kBS4z!uF,!sM-|O2O3f0O2i2`1H!w'$`!wIY!s+$Df!$WY$kaS4{!#;?1g01lMS4|f!#E9$3!}y2D!{-$O4S4}!wh:?O1Q4|f!%h}$!}B'`f}O2S4~!wv/!uV-x!zH$50!x,;Ap!#Ek$!x,%|f5f4!%jh%!}^+4g!}O@G!}O&F!}O3yp!#8&'!}O,51!}O/@O2S5!#:$+@Q4|f6f5f4!uU%!}S1@!#:10f!vN%!#:&A!~w$K!}P'J!#:&;D!uD&L!sV+S53!#:#&!za'4xQ!y{0p+01@!y~+Q!yy9p!#=^$!y|%!ywAS54!~ECa2e2!s2$ai2b2e1!s2$b!s+$8!yo'Q!z97n2S55!z9-!y|@55!y|-!yr$!yXJ55!yX-!xZ$!xM055!xM1!ufC!u`%!uZ7g01oWS56!u_420CS57!u_L7!u_[7!u_A7!u_kQ!uZ71hS58!uZL8!uZ[8!uZA8!uZl1JQ3rQ3r!u]23MS59!u3%f0O4!#6/1!$+W%4S5:!ut:AO1Q59f4!uv&4!#61&!}n&S5;!#;+/iO3S5<!v9;Cp!#_+$!v9%9!ur%f3O4!#@b4Ip!#ws$S5=!#69?I!#69%H!#692{!sl,!#69,>!#69-BO2S5?!wU+BQ59f!z3'!#IF5B!#@h+5@!#6>+EO2S5AQ!#6A?Ep!#x'$!#6A$L!#@k%5BQ!#6D4F!uO&N!sY+S5C!#@k%5D!#>&/4wi2c2e!#R6$c!#6V4!uV$E!#6YDC!#6Y&S5F!#=Uc=!s+$D!s+$<!s+$;!z=,!zd&1`!#B<0252S5G!zd0!zOAG!zO0!zB$!z4KG!z40!y#$!xr1G!xr35@Q5AQ5BQ!wE/!#:f$!v|,!vXf!vR%?i2d1k!s1$d!v]3n0112=01081112_1112D31!#N3+!s1C41!#NI/!s4%d!#NI$f{fuf1fj!ut$4f3O8!u%$!x=%P!tH$:01!$Z&%mO1!sD$:O:Q!&$O'p!#`T'fmO4g026W!s@-4p!#5m$!#ZC&!s0,f{fzQ2!zH$j!s'$fYO;Q1OQ3rQ3ZQ3s!#D?$28OS5Hp+025Q21O2S5IO!#wI'2:9S5J!#f0,k!|c06Q2Jf}f|O!#bV&4Q1L!&+w,12I!#nD+!sY%4Q2Jf{fz!}8%K!#}S%9Q5KQ!tT%4!tT$O2Q3{O!$+n+!u%-!sN&6!sN'!ty$Q!tt0l!tt07Q2Jf~f}!ttN5Q2Jf|f!tP$S5L!tt,LQ!v=$!tj%!#p/125!#p/$28!~^$!wa$23O5p+02!~h$!u=78!w;&M!u@9n!u@09!#4s%!$C7%!tk$N!uIJ8!sb&@f~!s_%O!uL,OQ!tN$!uL'!s_'5N!sI,N!t~&9!we/!uw39!uw&<!uw%8!wD$!uw%6!uw%!t_-;Q4m!sp%!t0$!s;%<!tt&!#K9%2O2!tF&<!tF/g02;9!{k-=!w%$!#??+p!$7;&D!$J19p+023flO<g02=2S5P!tS0=!tS&!si%!vL%Q!tV&=!tV'!sQ,!t/4O2S5RO2S5S!v^,S!sf,F!uM%Q!w3%YQ1`!sB&>!t&$!s6$!t_+hf0!t;+?Q!s}%T!s},T!sa&?!s}'4hO2O!#HV$_f0Q1rg02=LS5!w^$>Q1r!#tP~!#tP%g02?7S5V!#tU%1rO2S5W!#tUG5WQ4?g02?^!sq$!$,?$xO2Q1?O3S5X!#tmD1OQ!#{1'!{7%!#t}6S5YO3O6Q!xh2>!xh&!#CG%!xh$Z!$Cb$!sG'!wI%[!wI,[!x+,!xH&Z!xH4?!xH+!t<&s!xE$!$2^$!wq$2Q1rQ!wl%?!s1$!tn%!xt'!tR%!}&%!s~-@!s~,!#3a,!#hi$!#3S328!#3S/C!ub&!$Hf%!ub$\!#3S9!ts&8!ts,@!ts/!#5,-!tw$!tK67!tK0B!tK&!#EC$!tK%]!#4x;!uh-A!w+$!|205]!yy&^!t'+!wk%_!wk,_!w6$5]!|'-2Q2>!uC&AQ2>!#}P~!#}P&!{y+2>O2S5`!{yI`Q4?Q!{aJ!#6_$2>O!$:h$>!{i>!{f7AQ5=O2S5a!{Z/A!vm&b!vm,b!t1%5a!{P-!#Hg$!#Hv%;!s?%!wl/\!$M:%9!&2_,O2S5c!s},c!s}&\!#4r/2;g02@A!t|+5^Q29Q!$I:05d!sl,d!sl&!x[$!tF$`!tq$!#J/%!#H`$e!#KM&!u/&!s<%f!$=N%12Yg02Alf0!$+:%53!{<&`f0Q53O3S5geQ5g!yL01`!yO3g02CLS5hQ1`f!tu$i!yY'g02CjS5j!y^Tg02DNS5k!s1%E1S5l!uW$7O2S5mQ5WO3S5nQ5V!yI,S5oQ1_Q49O1Q!t@V!zx&5m!su+p!su+!{o:5p!{:Bm!{:0S5qO7O8O8!{A;i2e4__x!#\B$eQ!#6F&f0!#5n+S5r!{d%!w/%s!{t+f2O2S5tQ3Tf!sP'u!$CW0pB112ef0f4f8f<O3!|:5i2f5heq_!ti%fO2fCfA!$&i%!yW'C!#Q{$g02ETp!#QS%2:p+01@!$^4-fAfoO7!wy$!to$!$QR'0!}j$f0Q2?O!#FV&!sj$<!zv&1!%]c'DO1!#5y/?p+02Ip+02;f!sY$E!sY%p+020O2f0!{f0!t'$@!#7J6<f0!$K=T!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~3iO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$WS5v!%mw'012Yf5Q5v!%fa&!&BP&`f2Q5CO3S5weS5xQ5wQ3f!%oH$Q5vO1S5y!%bU%ZQ1r!%n:%zQ3qQ!'3H%ZQ1`!&]m%@!s4%!%f'$GNS5{Q3\O1i2g1y!sG$g!sM%S5|Q!s}$g02GlS5}!&1F%!sx&sQ3s!s{/!t-/r!'%7&sf0O1!%jV%@S5~!uQ$!sD'!tt$60O<S61!u+%Q60O<!%o\P!%w`A5VQ!%x5,!%nc95z!&m58!%e0'EfCO6Q!w>&!%j|0!s%+2HQ43g02HQS62g02I=S63!w'%IfS64!sM$fO2S65Q!s?$Q!s:&cQ1dO1O2S66!s9'dO2S67O3S68O3g02JOS69O2!v+'O3S6:!%l>,K;S6;!sx$!s+-!%lP$4O2f2!vT'O4S6<f4!s5,f1!sS03O2S6=!sG/O4S6>!w3+!%koV5mg02KYS6?Q!%m+%<O2S6@!%k,&6A!%lv_5m!xQ$!t$%;O2S6!&rm&S6C!t$ak!s+$!t$%8O2S6DQ5`O3!%m<06E!t3f6BQ5W!t$4F!%o8+!si@n!%w208!s$%!{S;!%nm$i2h4__x!}O%hi2i4__x!#4/$ii2j4__x4!s4$jQ!{J/!%st%f3O3S6G!'A<$2O2S6HQ3TQ29f4!%x6%{O2S6I!s;+!~H%J!s>&KQ6K!%oR1!%o^1!s+$h!s+$!'vc$jf0!'WR,p+01K!%oI%IO2S6Lf5fJf_fc!&:%%!}~0!}|%!}t?!}q$Q62!}N'!}W2eO2S6MQ66O3O3Q!}?$!sX1g02L@S6N!s1&i!s-%MJ!'AJ&6OQ65O3!s|'MQ!~:%P!st&S6Q!~8,O3!#5B'!~256=f3!~'/R!~:/f!#5t'O4!}iC!}+Dg02MhS6S!{9\@!{9%5V!s7&4>!|Z'6!v5+TO3S6U!&#XH!s|%U!}9%5VQ!#3H'O7!uA+!t}Xn!st$T!tTOT!tT+!%yw'!%xz@!}'%!|{%!|s%Q!|b42O3!&$$'!+T#%S6V!&#=$!|s%W!&#6'6W!|v$f3!&#5$!s\$3<f3!sG'f3!sF%2O2!%yM6!|m/!|g0Q!|X$7O5!|T;fSfWfGfNfIO=g02NLS6XQ1A!s%$Og02NfS6Y!%wd%g02PES6Zg02QbS6[p+02F!&&k%!,/3,6\p+02<g02SRS6]!sc&O1O5Q6ZQ6[f0!%y/+1O2g02U2S6!&cn$fFg02VPS6_O3Q!sb0O!'K9$2XCS6`!tH$!'Q:'@Q3_f0g02Z1S6aQ19Q4WQ4yg02ZT!s4%O2dO3O2fFO!w#$i2k5regs'!x%$kO2Q!uk-Q!uf+!t}%p+02GQ!uK%=Q!uFB2O2Q!uA%=fGQ!u<:Q!u7%G!u72Q!u2-O3S6bO2S6cfG!u&%!ty%!&@[2!'Z[%2!'Z[$!&>r$!'Z[$2!'Z[%!uI;I!uI&?!uIC4!uI+?fI!uIBI!uI-6cfI!u1%!tP:J!tP&@!tP81!tP,5!tP+@fJ!tPBJ!&9N'!vs$1Q6bO2fJ!&Y[$!vZ1K!vZ&N!vZ%J!u7$!vZ%H!vZ$!u&6L!u&&B!u&83!u&,7!u&+BfL!u&BM!&y8$!u&'4!u&%M!u&%!sK'Nf5!sK/5!sK%NO!'`^22O!uM&R!uM%N!t0$!uM%L!uM%!sv$Pf7!sv/8!sv%QO3g02[7p+02!sl$Tp+02!s~$Rp+02Q!sa$!t5$p!{v$!&S`$!'&%$U!'p>5p!'T4+!&|z@[!&Zk%Z!&Zk1p!&X^&!sl%!&Zn'f9!v~&HfR!v~$S6d!uf'1H!+Og&!#4D%Q1`!x<7SQ5e!,Rl0!ui+V!ud+RO6!x[8:!x[,>!x[+IfS!x[8!}t$_f!&N;&U!wb%AO6f1f0Q6dQ1FQ2}Q3rQ5v!&@9%!&\5&fTO2S6e!#N9'!&Bo+D!'=Z&c!u,$!vg&\!vK$O2O2S6f!#P|'@Q6fO3S6geQ6g!#Py%29Q6eQ5yO2S6h!&C>$!s<+!#:L$i!s<&!#Q+;5|Q6hQ6ig02]3S6!#E31!#Bj$9!#Pc9!s1-!sJ$!s%$\!#BI$]Y!s7%g02^<Q29!'_F$O4!up&!'a\&6kQ6e!t}$!v#$6eO2!#R@$Q61OBQ3{Q3{!#Qp&{O2S6l!#QD1!tw/!#N@+Q!#M9D!#LTD!#KtD!#K1D!#JQ,5o!#J#H!#?z-!s+$jS6m!u^1GQ6HQ6IQ6KQ3ZQ!#I<%!#I6RS6nf0fD!#I9/Y!zp&WO2S6ofCfXfmfq!#I96!#T9&g02^`Q1DQ6_O2S6pg02_@S6q!&Jt+!sw$SO2Q3sQ6pO1S6!&K''3rQ3gf0Q5vO2S6s!&Ci-fVO!'g-$IQ1E!}R&MfWQ6_!&D'&9f0Q3sf2O1!|9%tO4Q1NQ1Dg02a@S6uQ1Df2!sW'C!'V[$6vO4O2S6wO3i2l1!&`D$lg02a\Q6_p+02LfVf1f2!~'1gf2!&tl$!&{%$Q6pQ6qO6O6fCfBO6i2m2Hj!sD$mi2n1!s1%nQ3rQ6s!u9%!#9Q&Q29fCQ3s!'#N$!&<Z$N!v^$!t~$1Q6_Q6vO4S6xO2!&<m/ng02cKS6yQ1|g02clS6z!#4Q%p+02Vf2O3S6{!#7\+^p+01]O2S6|!+9X06}!#7b2^!#7b%]!#7b%S6~!+9a$70!#7h%Q!sx,Q21O4S71O3g02eZS72g02f5S73Q1kQ1kO2S74!#Cr$fOS75!tl$Q6|Q3sQ1kO1S76O3S77!v7$!'%$$DO1S78O1S79g02h8S7:!uQ&f2g02iT!sj'O2S7;Q1k!xZ%78g02k9S7<Q1k!&g'%V!u_+2!u@$7=O3S7>O2!#6j/!sr'?!#6^'BQ7?O3S7@eS7AQ7@Q3fQ74!{'$M!+0L$7B!'My+73Q3sQ3Zg02lAS7C!w#$M!'bK&!sT$D!s:&7DO<g02lcS7E!{g%7F!s}$;Q6rO2S7G!#_El!&O^%!tN$HQ5VQ7H!#_PB7B!#_P6i2o4cstr!s4$o!~K'Q72Q77Q7>Q!vA+!&F~'CO2S7!&aF$TfC!#7T$7J!&P<+76O2S7K!#L|%C!s6&L!sO&!u$$NO2S7O!#Aj$!sq%!sg/!uL%!#NM&C!s6&Q!sg&RO2S7SO2S7TO2Q3pQ7IQ7!sm$7Tg02mHS7U!s4$IQ1\p-0Q7IO2O3!sP$JQ7N!s+$SQ7U!s/$J!sK'J!sK+KQ7MQ7PQ7R!#<<@2;!'TS%76Q2MQ!#ezM5~!yH-S7V!'U%$!t8=7LQ7QQ!#=I^6kfCfC!zt%fCO2!u&&7V!#<i'6lO<O6O6O6Q7FQ!zi2!&Q@4Q!&Q1+!#;X:!&P4D!&O_H!s@:q!&Y+]!|;-!#beEmQ7HO3S7W!&Rd07XO7!#V{H!sl$rQ!&PS$5t!s+$u!{\$!{K%N!&YM%!#V08f0fGfKfO!&PW6!}l2!}:,?O!']1&7?!&`v%OQ!}K'Q7?!}L$!tE-S7YeQ!s&$7e!'VE/7?O2S7Z!&OH%79Q!#7W+3f0!#7G,Q!#7B-W!#7B2[!#H#%:S7\!#></UO2S7]!{4$!t,3Q5e!t-%!sd+l!ti%fUQ7\Q2}!#8e$mnQ1DQ1k!#Jy$7^Q78!ty6V!ty-f0O2S7_O3i2p1l!t$$pQ1\!u;$^!#8v$!t$$nM!~1$DQ3r!#=L%0!#=L&!#>6$S7`g02niQ1dQ1kO2O4S7aQ7^!'5a$78Q7a!t\74fW!uO&_!uO&pg02oE!up,1kfVQ7`!#:h/W!#=Y%!'yd%!vu$b!#:t'CQ7bO3S7ceS7dQ7c!#JW,o!#7%%e!#JW/o!#6V%f!#JWE7eQ7f!#4/aQ6oQ6o!#Iu&o!#42:!#4+8!s%+!#Ip~!#Ipd7X!#IpZ!u[1!#Im0!#lJ$!ws$g!#IwWf0fH!#It/]!}3&[O2S7hfGf\fqfu!#l/;!#3g+!#I>&1kO2g0316!zq'5!#Fs'!t%&XO2S7i!#F~,Q6x!#UA$fE!u]$IQ1Ef6Q6tO1Q6w!#S~'3f1!{\0Y!{\&ap+01`!{\%j!{\+EQ7jO3S7keS7lQ7k!{\$gf2Q5vO2Q3T!#JV%!#}6%!'jU5f2!sI+!#{|&2O1O2S7m!#{v%60O<g032i!t#%1k!t#0!w]%n!t&B7m!#>/,f1O4Q7nQ7Ef3O1!#7W%3s!'J-%!#<ki!&d]E!#;K+!#uBH!&e:$!#}g&S7o!#;=F!&b`$!+-o$!,A:%!#:z0Q3sf8O1f5!'Cy%!#Es1q5cstr!#F6$q!zK%i2r3Hj!s9%r!#~g+Q7ifDO6O5!tK$!,f~$nO7Q7^f0O6!sL$`!#:B%!zi&KO2!{+$3P!&eQ$!#7J/2fU!#7J%=O3e!#;S&]!sW$5K!#:X%O6fB!&f7&!sd1Q7Z!se/7;g036=p!#]E%!#Np&3O6O4O4Q!#OF2Q6}O4eQ6yQ1|Q6{Q70Q71!#^g%2O!|M$OQ!#N-$!#8d'!#O?%^!#O?&7p!'>o$`!#I0+0O2S7q!wZ$f!'-k+E!}s0!}'1!s{&!#K0$O!'-m$!#R&/vO2S7r!&gd0!&pz&!#JZ%!#7w:!{;3!$%D-!u7$s!#vT7!#C8H!#s4'7H!#y0$?!sB'!sH'6TO3S7t!sG%!#MQ@!#7[-!u3&1I!wR$9!+@1$1!#d8'9!s:$f1O2!s9%3!#7:-f0p+01b!'>r/[p+01c!v{%!{g5!{X%!{I%!tB+!sf0Vg037mS7uQ6~!#6g$g039RS7v!s7&!tb%!sZ1Q7uQ6|!#7>%7v!s2&!u$&e!t7&!#SF'~O2Q3EO3S7weQ7w!zF&7Q!zF0X!yI&`!yI&_!v1+O!zD+!z:&Q2O!z`%x!#8T'!#Y$'!yw,!yl=2!{a+7p!t,$S7y!t`$x!{6529fE!tX$f1O2S7z!t%8Q!#Ah$!#?`@!$$:5!$$1$kO2S7{!s:'N!s+$O!sC'jO2!$#c+!s9%gO2Q68O3!$$`'S7|!t%&!s/+!t2,!sv'7{!sn3hO2Q67!sl-}!sl'}!sl3!tm,!sa%iO!$&N-7!tZ0~!sl'~!$%O-!s$'!$%W8<f5!$4G5!~//5O2!$%u-!sV/!$%hD!#:6B!~;,lQ1`Q2=O2S80!~80!$2G^6@Q6?Q80!srJ!$'?\80!&|^$81!$'B/6DO3S82!#QiM82!$%\'!u,+!u{b!#S?$!u{L!voC5VQ!$8<'!#HQd!u0F6D!t<KF!#W;~!#W;=!#`a%OO2S8!zv'S84!#;7I83!$/<%!'1O+!#WC&!s$/!#K^Ri2s4__x!#B3$sQ!#5g1!#HS$0Q7g!'O,%`f4f5!$/s-6!'0t&Q!'v<$S85!#Q9'85!$/P$6O2!s:&;f7!s0$f7f!sM$TQ29f7!$:6+!sK&8O2S86Q3TQ3D!#X''86!#bq%8!s9+!#b,%!vp$7!t_&8!s6$!#Yg<!s+G!#M{7!s+$sf0fHQ7h!#N+2cp+02\!#;i%d!#;i%c!#B4+5fGfIfPf\fqfsfuO=!#>IA7yeQ!#;8$!#Le'!#?x'FQ3sg03;6S88!w?$Mf2O2S89O1S8:O1S8;O2S8<!#;e%!'h\$!sI%=!x5'!s?$g03;VS8>Q2;Q89O2S8?O2S8@Q!sN$!#V/'!sW$O1!#UR/!s9+!z\${Q2ZO!'0;$!$Kf%Q8<Q8@!#cYbFfF!#cY%FO2Q8;Q8?!#e]Q8:!sZ&!'@A$!sZ%88!sL/!se$Q!u|$!#rx'@S8Ag03<3S8BQ89Q89!#PM%89O2O<O<OBQ8=Q8=!s='=O2!#X%&g03<`S8C!zY$!wd$3O2S8D!$8[$1!+>M&!s7$!wR%!wH&DO2S8EQ8D!$,D&3ZQ8DQ2;!sO,EQ2;!$1?%!s[%!t/%!}-$FO2S8G!u_$!#@p+p-0!s%%!wE-!#?g96MO3S8HQ67!$B#&!#>]'!#>S17sf1Q6=!#=nD!#;p:!#6A7g03=BS8I!sB7f5O6S8J!#9lAT!#>g+7H!$@`&!+Iz%2S8KO3S8L!#;t+!#7pV8LQ5VQ4>!#9b&!t}:6O6S8M!#=&G!#9E[8K!tSB7O6!#URJ7t!vY-WQ8K!#B7'!#9JPi2t4__p!~i%ti2u4__p!|a%ui2v4__p!#[N$v!zW6!|+$f!#9^&1Q89!{o/9!{o$f4O2!#8J,f3!#9U$!#5'+2!+2`$9Q2N!sR$3!#8%E!-3@$u!s+$vf0!#9Z$2O!#\s'3!}+$!}n&!}$%8O2O2f8f3fLf4f7!#_@/Xi2w!+T^%!$C2$wi2x3z!+T|%xi2y3H!s3&y!#8C$!#lN+!u='EQ3sQ!#8,'!z}$NO1!#\/$z!#hL$1`Q8!x'$!#M&$7Q5e!#Li'012_Q2}Q1E!$#z-Q8:!$#{'8!uU$!,_l$Ef0!s^,4g03=fQ1D!sc+O1S8PQ8PQ8OQ6!$^<$DQ!-j&&Q8PO2g03>CQ8:!#`g/Z!#;T%!+b~$O2O2S8Q!vr+FQ8QO3S8ReS8SQ8R!#yx%!$#`$88Q8!tE$TO2S8UQ3gQ8T!$,2$8V!xm,MQ8EO2S8WQ3TQ8E!$5?$8X!#y+$8UQ8VQ8WQ8X!#~'4Q!#}~'7DQ8!sc$!#8rB8AQ8BQ8DQ8!$7R&8DO2O<S8Y!+N0:!t#%8Y!#bG,S8Z!#w#'!#8q$!#7^$[!#8j0F!#8A+GQ8F!{n/F!#8_/G!#8_'S8\!#8b/!+S<$8]Q!#8_3Q!#8V/QQ6:!$R6?!#O-%f2Q7sO4!$R3:S8^!#8\o!#5':4O6!#P=L!#8T'4JO2S8_O3S8!'Rc&O7S8a!#8RX`!#8R0!t]F!sS+S8b!#8d~VQ8_!teH8_Q4?Q!#KM,c!#8y-!tLV!$,{$!$Sy'Q7o!#92Qt!zX,!#8W$!#30&0Q8NO3O2S8d!{j'N!{j-f0!{i$S8e!#8h&!'N:&!#J6$f!#36,f2!#hv$!,So%8g!$T/Atf0!#8D/9O2S8hO2S8if9f3f4f8!$T=/!#I:$w!#86$!#8/6O2O8!#^L'8<O2O1f4Q8:Q!#5Z'8VQ8XQ8Z!#3&&[Q8\Q!}|7!#<+/!#CZ2MQ68!#CL<!}a\!|?=8JQ!{@`8MQ!zA07o!ySRB012u!#?A85PQ!yQ$f3Q!y;+f5Q!y0$8g!xoA!#>X2ZQ2;f9!#Q_$8h!zE%!x{-7!x{R6Q8=!#n|+i2z2H!#TF$!+?h$?O4!#~Z'7pO2f0O6i2{3HD!#?V${!'c'%V!$Mx$!'b;$VQ2O!#k`;!'bGY!#WLB83!'ajM87!|c$O!#TR%f!$9k5!vG%!vE&3O6!#pO470O4eg03@C!#q&&2Kf2p!$@-3fRQ1@Q5PQ3TQ5fQ7!'b3+7b!v\&W!'pq&5f!y4%!'f},X!'p1/T!#{B%2O2S8jQ7j!ss,jf0O2Q8jO!'ot0!wZ&X!$vW+!x>%!#jl'p+01_!#=A$k!#5%'DQ8kO3S8leQ8l!x4&5Y!v34!ta&fQ!sa$!#Yj%k!'dy%!uB$g03B?!$FM%NfX!$FK2!$He,YO2S8m!$QP'S8n!$#p%012D!#W'+!t3&m!$Py$8o!$,H-8m!#6U%p!$,HE8oQ8p!$,Hb8m!tC$!#Bl$m!$P?/S8q!$,K@6mQ6nf0fJ!,%m0!v,&]O2S8rfIf^fsfw!$%oE!$I~%!v~0!yI/3O2S8s!tt$S8tQ3ZQ8nQ8s!yE+!w&-5PQ!sH&o!sH$S8u!#V:$!s<&p!s<&v!xN$CnQ8tQ8u!s+$vQ5{Q8tO1!wCG8qQ8sQ8s!v_'sO2O<!$=u:!#9^85Q!$p7'!$q_;8H!$qT/!$p[<!#VU$!#EP$R!#mc-!#Vg\!#BxA4!#ld-!#57@1!$mh1!#j>`T!#n/8!u=]!$p2SW!$p2k!{L$!,%O%!$oQ$0O!$#a&`f!+In$!sJ%2!$ok&6V!$odIJQ8r!|O&7O2f5fI!$oe;!}A4O6i2|2H!#<i$|!u+$!s+%@g03DV!#5l%KfUO3O:!sU%}2B!#6d$}i2~4Hlen!s4$~i302M'pB2130!s[$OCi313Ha!|e$31i325Hkept!s5$!+7L$2!,>>/1!,>>,`i333Hms!sS$3!sSC!s+$k!sL+1!sL,!,fC$!tp$=i345Hnone!ts$4i353Hus!s3$!vO%li366Hapart!s<$6!s+%i373Ws!s9%7i383Whi!s3$8!sL/!tx$8i393Wlo!s3$9!u,G37!sL'11!sL52129i3:3HK!s3$3:!s9$[!s+$\!s+$!wR%]!s+$^i3;2_H!s}$;i3<3R12!s3$<!t2+0!t29!sY'=3R11!s3$=!sYCi3>5Hretr!sU$>i3?4Hrok!s4$?!xLE@2R!t7%@!sR?!t7%A2X2!uu$A!s8$`i3B2X3!s8$B!s8'C2Hb!s8$C!s8%!t&$B!t<$Q!t0BQ!sR$A!sRIi3D2X!u0%D!sXKE2X!{k%E!sX11!sX<F1X!sW$F!sWI!sL$!+Ab$QQ1!,MN$Hg03F:S8wO!+_3/!,c=%Q3I!#^`%!s>2!s6+BQ12p-0f0Q!+^Q9!t=$=S8xQ4yQ3Ff0!+Gb'3Gf!+V{0!ti&!+AP,101!#5e$!u7'212:!sR-!+Cy$>!+-<$!,p:7uO1f;f:Q!,p:5uO1O!,p:,u!,p:9vO!+zJ~!+zJQ27!wn91NQ12fu!+\6$!wu5!wD&B!wD/C!wD8P!x0'1!,u&$p!wH0P!s+$4!sV-!+H=$A!wH+!-'b/oO1Q1xfo!,&o'_!#?m$!u9>o!u9B:!u9/;!u98O!u92_!u90O!u94!+JJ$C!s+$B!|R%i3G1p!->L$3G01!#8q$=12_f0f=!so&NpB213!si%Lf@f1f?O7!s4$KfEf2fDO7i3H4Hn95!sP$!+fF%i3I4Hsrc!s:$I!u3,3!#77$I!#3-AM!u/-M!}{&2wQ!}v4!-T4/8w!vg-!-N@32y!w82!sb>!-Vj2!w\%2u!w\-2v!w\8M!~5<M!~54!-J=%!yk4bfR!-JA%!y_ER!y_A2p!u%/q!u%8L!y_@L!y_4!-Me%!u,6L!-Mi%!u,EL!u,Bk!u,/l!u,8K!u,@K!u,4J!s+$F!u,4a!/9z$!u&EF!u&Bf!u&/g!u&8J!u&84!sP&J!u&'212H!sb4H!{m'V!{mP!/6'2!/5y$!{mIS!{m9T!u_/U!u_8H!{m<H!{m'212Gi3J1!{~$3Ji3K3HK!#3t$!x'$3Ki3L2H!#Az$L!t&,3;i3M2HC!s2$Mi3N1T!s1$Ni3O5model!s5$Oi3P4FUL!s`$3Pi3Q1R!s1$Qi3R1E!s1$Ri3S3c!%7p$3Si3T2c!#H2$Tg03FZ!#\/&!/[l%p!/YaGQ1KQ12!/XJ00!#v$$3TO:ei3U3SUM!s6$Uo").
Qed.

Lemma firstn_skipn_map_nth : forall {T} (d : T) k (l : list T) m, (m + k <= length l)%nat ->
  firstn k (skipn m l) = map (fun q => nth (m + q)%nat l d) (seq 0 k).
Proof.
  intros T d k. induction k as [|k IH]; intros l m Hm; [reflexivity|].
  cbn [seq map]. rewrite <- seq_shift, map_map.
  destruct (skipn m l) as [|x rest] eqn:Hs.
  - exfalso. pose proof (f_equal (@length _) Hs) as HL. rewrite length_skipn in HL. cbn in HL. lia.
  - cbn [firstn]. f_equal.
    + rewrite <- nth_skipn, Hs. reflexivity.
    + replace rest with (skipn (S m) l).
      2: { replace (S m) with (1 + m)%nat by lia. rewrite <- skipn_skipn, Hs. reflexivity. }
      rewrite (IH l (S m)) by lia. apply map_ext. intros q. f_equal. lia.
Qed.

Lemma popfree_facts_sound : forall E M lb lk cnt c s K (base : word),
  bv_unsigned base = estart E (SA lb lk) ->
  (K <= Z.to_nat cnt)%nat -> 0 < cnt -> estart E (SA lb lk) + 4 * cnt <= 2 ^ 64 -> 0 <= estart E (SA lb lk) ->
  know_ok SEGS E (wbytes M base (pf_bytes c s (Z.to_nat cnt))) (popfree_facts lb lk cnt c s K).
Proof.
  intros E M lb lk cnt c s K base Hbase HK Hcnt Hhi Hlo. unfold popfree_facts. apply Forall_forall. intros Kx Hin.
  apply in_map_iff in Hin as [t [<- Hint]]. apply in_seq in Hint.
  set (D := estart E (SA lb lk)) in *. set (j := cnt - 1 - Z.of_nat t).
  assert (Hj : 0 <= j < cnt) by lia.
  cbn [kentry_ok]. split; [lia|].
  assert (HDj : estart E (SA lb (lk + 4 * j)) = D + 4 * j) by (unfold D, estart; cbn [a_base a_off]; lia).
  split; [unfold flat; rewrite HDj; cbn [Z.of_nat]; lia|].
  rewrite adenot_SA, HDj. cbn [edenot].
  rewrite word_to_le_bytes4_Z.
  replace ((c + Z.of_nat t * s) / 16) with ((c + (Z.of_nat (Z.to_nat cnt) - 1 - j) * s) / 16) by (f_equal; f_equal; lia).
  rewrite <- (pf_bytes_cell c s (Z.to_nat cnt) j) by lia.
  assert (Hlen : length (pf_bytes c s (Z.to_nat cnt)) = (4 * Z.to_nat cnt)%nat) by apply pf_bytes_length.
  rewrite (firstn_skipn_map_nth (Z_to_bv 8 0) 4) by (rewrite Hlen; lia).
  assert (Hu : bv_unsigned (Z_to_bv 64 (D + 4 * j)) = D + 4 * j) by (apply u64_lit; lia).
  apply rdn_of_nth; [rewrite Hu; lia|]. intros q Hq. apply rdn1_overlay. rewrite Hu.
  replace (D + 4 * j + Z.of_nat q) with (bv_unsigned base + Z.of_nat (Z.to_nat (4 * j) + q)) by lia.
  apply wbytes_nth; rewrite Hlen; lia.
Qed.

Lemma summary_popfree_sound :
  popfree_spec SEGS (x_popfree A) ->
  forall args, node1_stmt SEGS VSEGS A nx0 LIMIT SINV argH FS0 always (fun cs => summary_popfree A nx0 cs args).
Proof.
  intros SUM args cs cs' E R FULL model T HC _ Hn Hk.
  pose proof HC as HKN. apply co_know in HKN.
  set (M := MR E cs model FULL) in *.
  unfold summary_popfree in Hn.
  destruct (Z.eqb (pc cs) (x_popfree A)) eqn:Hpc; [|discriminate]. cbn [negb] in Hn. apply Z.eqb_eq in Hpc.
  destruct args as [|[K| | | | | | |] [|]]; try discriminate.
  destruct (reg_lit cs 10) as [i|] eqn:H10; [|discriminate].
  destruct (reg_lit cs 12) as [c|] eqn:H12; [|discriminate].
  destruct (reg_lit cs 21) as [s|] eqn:H21; [|discriminate].
  destruct (reg_lit cs 19) as [n|] eqn:H19; [|discriminate].
  destruct (split_lit (eaddz (reg cs 11) (- (4 * n)))) as [lb lk] eqn:Hspl.
  destruct (xlo (kn cs) (reg cs 11)) as [el|] eqn:Hel; [|discriminate].
  destruct (xhi (kn cs) (reg cs 11)) as [eh|] eqn:Heh; [|discriminate].
  match type of Hn with (if ?cnd then _ else _) = _ => destruct cnd eqn:Hcond; [|discriminate] end.
  repeat match type of Hcond with (_ && _)%bool = true => apply andb_prop in Hcond as [Hcond ?X] end.
  apply Z.leb_le in Hcond.
  repeat match goal with
         | Hl : Z.leb _ _ = true |- _ => apply Z.leb_le in Hl
         | Hl : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in Hl end.
  repeat match goal with Hl : context [two64] |- _ => change two64 with (2 ^ 64)%Z in Hl end.
  match goal with Hl : fresh_ok nx0 cs = true |- _ => rename Hl into Hfresh end.
  match goal with Hl : kwritable_x _ _ lb lk _ = true |- _ => rename Hl into Hwr end.
  match type of Hn with Some ?x = Some _ => assert (Hcs : cs' = x) by congruence end. subst cs'. clear Hn.

  destruct (w_reg_lit_sound E cs R FULL model 10 _ HC ltac:(lia) H10) as [R10 Hi].
  destruct (w_reg_lit_sound E cs R FULL model 12 _ HC ltac:(lia) H12) as [R12 Hc].
  destruct (w_reg_lit_sound E cs R FULL model 21 _ HC ltac:(lia) H21) as [R21 Hs].
  destruct (w_reg_lit_sound E cs R FULL model 19 _ HC ltac:(lia) H19) as [R19 Hnn].
  pose proof (w_reg_sound E cs R FULL model 11 HC ltac:(lia)) as R11.
  pose proof (xlo_sound SEGS E M (kn cs) _ _ HKN Hel) as Hel'.
  pose proof (xhi_sound SEGS E M (kn cs) _ _ HKN Heh) as Heh'.
  repeat match goal with Hl : context [two64] |- _ => change two64 with (2 ^ 64)%Z in Hl end.
  set (ew := edenot E (reg cs 11)) in *. set (e := bv_unsigned ew) in *.
  pose proof (u64_range ew) as Her. fold e in Her.
  set (cnt := n - i) in *.
  destruct (kwritable_x_sound SEGS E M (kn cs) (kn cs) lb lk (ELit (4 * cnt)) HKN HKN Hwr) as (Wst & Wlo & Whi).
  rewrite elenZ_lit in Wst, Whi by lia.
  set (D := estart E (SA lb lk)) in *.
  pose proof (w_split_lit_denot E _ lb lk Hspl) as Hsd.
  assert (HloD : edenot E (eaddz (reg cs 11) (- (4 * n))) = Z_to_bv 64 (e - 4 * n)).
  { unfold eaddz. rewrite mkAlu_denot. cbn [edenot]. apply bv_eq. rewrite u_add64. fold ew. rewrite u_lit64. unfold two64.
    rewrite u64_lit by lia. fold e.
    replace (e + - (4 * n) mod 2 ^ 64) with ((e - 4 * n) + 1 * 2 ^ 64).
    2: { rewrite <- (Z.mod_add (- (4 * n)) 1 (2 ^ 64)) by lia. rewrite Z.mod_small by lia. lia. }
    rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  assert (HD : D = e - 4 * n).
  { assert (HDdef : D = bv_unsigned (edenot E lb) + lk) by reflexivity.
    rewrite HloD, <- HDdef in Hsd. apply (f_equal bv_unsigned) in Hsd. rewrite !u64_lit in Hsd by lia. lia. }
  destruct (SUM R M i e c s n R10 ltac:(unfold e; rewrite Z_to_bv_bv_unsigned; exact R11) R12 R21 R19
               ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
               ltac:(rewrite <- HD; apply Wst; lia)) as (regs' & Hms & G10 & G12 & G14 & G15 & Gkeep).
  set (M' := wbytes M (Z_to_bv 64 (e - 4 * n)) (pf_bytes c s (Z.to_nat (n - i)))) in *.
  eapply (call_core cs E E R FULL model T (pc cs + 32) _ _ (nxt cs) regs' M' HC Hfresh (env_agree_refl _ _)).

  4: { intros R' FULL' model' HC' Hfs. apply (Hk E R' FULL' model' (conj (env_agree_refl _ _) (env_agree_refl _ _)) HC' Hfs). }
  - rewrite Hpc. exact Hms.
  -
    apply regs_ok_pointwise. intros r Hr0. rewrite !nth_sr_upd.
    pose proof (co_regs _ _ _ _ _ _ _ _ _ _ _ _ HC r) as HR. unfold sr_get in HR.
    assert (Hrz : bv_eqb r 0%bv = false).
    { unfold bv_eqb. apply Z.eqb_neq. intros Hc0. apply Hr0. apply bv_eq. exact Hc0. }
    rewrite Hrz in HR.
    destruct (Nat.eqb (ridx r) 15) eqn:E15.
    { apply Nat.eqb_eq in E15. rewrite (reg_of_ridx r 15 E15). refine (eq_trans G15 _). rewrite HloD. reflexivity. }
    destruct (Nat.eqb (ridx r) 14) eqn:E14.
    { apply Nat.eqb_eq in E14. rewrite (reg_of_ridx r 14 E14). refine (eq_trans G14 _). cbn [edenot]. f_equal; f_equal; lia. }
    destruct (Nat.eqb (ridx r) 12) eqn:E12.
    { apply Nat.eqb_eq in E12. rewrite (reg_of_ridx r 12 E12). refine (eq_trans G12 _). cbn [edenot]. f_equal; lia. }
    destruct (Nat.eqb (ridx r) 10) eqn:E10.
    { apply Nat.eqb_eq in E10. rewrite (reg_of_ridx r 10 E10). refine (eq_trans G10 _). reflexivity. }
    apply Nat.eqb_neq in E15. apply Nat.eqb_neq in E14. apply Nat.eqb_neq in E12. apply Nat.eqb_neq in E10.
    rewrite Gkeep; [exact HR| | | |]; intros Hrr; [apply E10 | apply E12 | apply E14 | apply E15]; rewrite Hrr; reflexivity.
  -
    assert (Hlen : length (pf_bytes c s (Z.to_nat (n - i))) = (4 * Z.to_nat cnt)%nat) by (unfold cnt; apply pf_bytes_length).
    assert (Hbase : bv_unsigned (Z_to_bv 64 (e - 4 * n)) = D) by (rewrite HD; apply u64_lit; lia).
    unfold know_ok. apply Forall_app_intro; [|apply Forall_app_intro].
    + fold cnt. apply (popfree_facts_sound E M lb lk cnt c s (Z.to_nat K) (Z_to_bv 64 (e - 4 * n)) Hbase); lia.
    + destruct (Z.ltb K cnt) eqn:HKc; [|constructor]. apply Z.ltb_lt in HKc.
      constructor; [|constructor]. cbn [kentry_ok]. rewrite elenZ_lit by lia. split; [unfold flat; lia|].
      intros q Hq. fold D. replace (D + q) with (bv_unsigned (Z_to_bv 64 (e - 4 * n)) + Z.of_nat (Z.to_nat q)) by lia.
      subst M'. apply wbytes_defined; rewrite Hlen; lia.
    + eapply w_know_ok_havoc; [exact HKN | | apply wbytes_grows].
      intros x Hx. rewrite elenZ_lit in Hx by lia. fold D in Hx. subst M'. apply wbytes_out; rewrite Hlen; lia.
Qed.

Theorem node_x_sound_XIMemset :
  fill_spec SEGS (x_imemset A) 256 -> x_stmt SEGS VSEGS A nx0 LIMIT rz SINV argH FS0 XIMemset.
Proof. intros SUM args. exact (summary_fill_sound _ _ SUM). Qed.

Theorem node_x_sound_XMemset :
  fill_spec SEGS (x_memset A) two64 -> x_stmt SEGS VSEGS A nx0 LIMIT rz SINV argH FS0 XMemset.
Proof. intros SUM args. exact (summary_fill_sound _ _ SUM). Qed.

Theorem node_x_sound_XIMemcpy :
  copy_spec SEGS (x_imemcpy A) -> x_stmt SEGS VSEGS A nx0 LIMIT rz SINV argH FS0 XIMemcpy.
Proof. intros SUM args. exact (summary_copy_sound _ SUM). Qed.

Theorem node_x_sound_XMemcpy :
  copy_spec SEGS (x_memcpy A) -> x_stmt SEGS VSEGS A nx0 LIMIT rz SINV argH FS0 XMemcpy.
Proof. intros SUM args. exact (summary_copy_sound _ SUM). Qed.

Theorem node_x_sound_XMemIsZero :
  miz_spec SEGS (x_memiszero A) -> x_stmt SEGS VSEGS A nx0 LIMIT rz SINV argH FS0 XMemIsZero.
Proof. intros SUM args. exact (summary_miz_sound SUM). Qed.

Theorem node_x_sound_XIStrncpy :
  istrncpy_spec SEGS (x_istrncpy A) (x_sealed A) -> x_stmt SEGS VSEGS A nx0 LIMIT rz SINV argH FS0 XIStrncpy.
Proof. intros SUM args. exact (summary_istrncpy_sound SUM). Qed.

Theorem node_x_sound_XPopFree :
  popfree_spec SEGS (x_popfree A) -> x_stmt SEGS VSEGS A nx0 LIMIT rz SINV argH FS0 XPopFree.
Proof. intros SUM args. exact (summary_popfree_sound SUM args). Qed.

Lemma hs_dsts_saved : forall x, In x AsanHeapSortDef.HS_DSTS -> In x caller_saved.
Proof. ltac2:(KReplay.run1z (kr_t_AsanPlanSoundSums ()) [] "##ump%1p%2p%3p'2g01O]S10g03HFS11Q10f!s3$]O3g02=2S12g00?mS13Q10g00_mS14Q!s%-g00`LS15O1!s$'S16f1O3Q!su%1g019bS17Q10!sX$6O1S18Q!s7,8O1S19!s7-!s%+9!sw':O1S1;!sI-;O1S1<!s7-<O1S1=!s7-=O1S1>!s7->O1S1?!s7-?O1S1@!s7-@O1S1A!tW7!s%8A!ui,!s$/S1Bg01SCS1CQ10O1O3S1DO3S1EO3S1FO3S1GO3S1HO3S1IO3S1JO3S1KO3S1LO3S1M!vZ+2g03JDS1NO3f0Q!wI$Q16f2O3g00VWS1O!s8%!s+$!x'%Q1NO3i201xpB0120S1Pg03KlS1Q!sg'4Q15O1Q16O3Q12!s}+!s7$S1R!s:-8!sK39!s73:!s73;!s73<!s73=!s73>!s73?!s73@!s73A!s73B!s734Q1BO1S1S!s?6SO1S1T!s?6TO1S1U!s?$g01jIS1VO2!s$=S1WO2g03LFS1XQ1RQ1Wg00ZoS1Y!vq%O2O3!x;'!w$$NO3ef3f0O6i211H!wi$1f0O1!x_'Q!xl%!wH,f!sg+f3Q1L!s3+4Q!y+18f4O3Q!y#&8Q1PQ!x_58O!x_28O3S1Z!x_1!s:$[!xb1!s_1:!s73;!s73<!s73=!s73>!s73?!s73@!s73A!s73B!s73S!s73T!s73U!s7&!xE>S1\O2S1]O2!v`$ZQ1]Q1XQ1[Q1\Q!xG&8!xG%!wS'!vV$!xI$5f0O6!xD44!x#&!vq,f5!sb'f5Q1K!s3+6!xD29f!zb$!xD%9!xD99O!xD29O3S1^!xD1!s:$_!xD1!s:$`!xG1!ss1;!s73<!s73=!s73>!s73?!s73@!s73A!s73B!s73S!s73T!s73U!s7&!xG<S1aO2S1bO2S1c!xJ&^Q1c!s/$_Q1b!xS$`Q1a!xS'9!xS'!wd'!vS$!xU$7!xU86!x8&!v],f7!sb'f7Q1J!s3+8!xU2;f!zT$O!w;'!xU7;O!xU2;O3S1d!xU1!s:$e!xU1!s:$f!xU1!s:$g!xX1!s:$h!x[1;!x[3;!x[3;!x[3;!x[3;!x[3;!x[3;!x[3;!x[3;!x[3;!x[<S1iO2S1jO2S1kO2S1lO2S1m!xa&dQ1m!s/$eQ1l!s/$fQ1k!s/$gQ1j!xs$hQ1i!xs';!xs,!xw/;!xw&9!xw88!xZ&!vh,f9!xj+9Q1I!s3+:!xw2<f:!xw,<!xw9<!xw3<O3S1n!xw1!s:$o!xw1!s:$p!xw1!s:$q!xw1!s:$r!xw1!s:$s!xz1<!xz3<!xz3<!xz3<!xz3<!xz3<!xz3<!xz3<!xz3<!xz:S1tO2S1uO2S1vO2S1wO2S1xO2S1y!x}&nQ1y!s/$oQ1x!s/$pQ1w!s/$qQ1v!s/$rQ1u!y-$sQ1t!y-'<!y-1!y0,<!y0&;!y08:!xk&!ve,f;!x{+;Q1H!s3+<!y02=f<!y0,=!y09=!y03=O3S1z!y01!s:${!y01!s:$|!y01!s:$}!y01!s:$~!y01=O3S20!y01!s:$1!y31=!y33=!y33=!y33=!y33=!y33=!y33=!y33=!y38S2!s'$3O2S24O2S25O2S26O2S27O2S28!y6&zQ28!s/${Q27!s/$|Q26!s/$}Q25!s/$~Q24Q1QQ20Q23Q1XQ21Q22!y?'=!y?3!yA,=!yA&=!yA8<!x|&!vb,f=!y4+=Q1G!s3+>!yA2>f>!yA,>!yA9>!yA3>O3S29!yA1!s:$:!yA1!s:$;!yA1!s:$<!yA1!s:$=!yA1!s:$>!yA1!s:$?!yA1!s:$@!yD1>!yD3>!yD3>!yD3>!yD3>!yD3>!yD3>!yD6S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2GO2S2H!yG%29Q2H!s/$:Q2G!s/$;Q2F!s/$<Q2E!s/$=Q2D!s/$>Q2C!s/$?Q2B!yP$@Q2A!yP'>!yP5!yR,!xb%ef?!yR8>!y5&!v_,f?!yE+?Q1F!s3+@!yR2?f@!yR,?!yR9?!yR3?O3S2I!yR1!s:$J!yR1!s:$K!yR1!s:$L!yR1!s:$M!yR1!s:$N!yR1!s:$O!yR1!s:$P!yR1!s:$Q!yU1?!yU3?!yU3?!yU3?!yU3?!yU3?!yU4S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2Z!yX&IQ2Z!s/$JQ2Y!s/$KQ2X!s/$LQ2W!s/$MQ2V!s/$NQ2U!s/$OQ2T!s/$PQ2S!ya$QQ2R!ya'?!ya7!yc,?!yc&A!yc8@!yF&!v\,fA!yV+AQ1E!s3+B!yc2@fB!yc,@!yc9@!yc3@O3S2[!yc1!s:$\!yc1!s:$]!yc1!s:$^!yc1!s:$_!yc1!s:$`!yc1!s:$a!yc1!s:$b!yc1!s:$c!yc1!s:$d!yf1@!yf3@!yf3@!yf3@!yf3@!yf2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2lO2S2mO2S2n!yi&[Q2n!s/$\Q2m!s/$]Q2l!s/$^Q2k!s/$_Q2j!s/$`Q2i!s/$aQ2h!s/$bQ2g!s/$cQ2f!yr$dQ2e!yr'@!yr9!yt,!#3i$efC!yt8B!yW&!vY,fC!yg+CQ1D!s3+D!yt2AfD!yt,A!yt9A!yt3AO3S2o!yt1!s:$p!yt1!s:$q!yt1!s:$r!yt1!s:$s!yt1!s:$t!yt1!s:$u!yt1!s:$v!yt1!s:$w!yt1!s:$x!yt1!s:$y!yw1A!yw3A!yw3A!yw3A!yw0S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35!yz&oQ35!s/$pQ3!#AE$qQ33!s/$rQ3!sJ%sQ31!s/$tQ30!s/$uQ2~!s/$vQ2}!s/$wQ2|!s/$xQ2{!z'$yQ2z!z''A!z';!z,,A!z,&E!z,8D!yh&!vV,f!#4n+EQ!#f1'!s8&F!z22BfF!z2,B!z29B!z23BO3S36!z21!s:$7!z21!s:$8!z21!s:$9!z21!s:$:!z21!s:$;!z21!s:$<!z21!s:$=!z21!s:$>!z21!s:$?!z21!s:$@!z21!s:$A!z51B!z53B!z53B!z5-S3BO2S3CO2S3DO2S3EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3M!z8%36Q3M!s/$7Q3L!s/$8Q3K!s/$9Q3J!s/$:Q3I!s/$;Q3H!s/$<Q3G!s/$=Q3F!s/$>Q3E!s/$?Q3D!s/$@Q3CQ1XQ3AQ3B!zA'B!zA=!zC,!#;P$efG!zC8F!y~/V!s;&H!z%&n010!s#%!s^,n20!s<'2110!s3&!sF01!sF11!sF~!sF~!sF~!sF;!s+$0o").
Qed.

Lemma hs_facts_sound : forall E M' T n tbl,
  AsanHeapSort.RECS n tbl -> 0 <= T -> T + 16 * Z.of_nat n <= 2 ^ 64 ->
  (forall j, 0 <= j < 16 * Z.of_nat n -> rdn SEGS M' (Z_to_bv 64 (T + j)) 1 = Some [Z_to_bv 8 (AsanHeapSort.tbyte tbl j)]) ->
  know_ok SEGS E M' (hs_facts T (AsanHeapSortDef.hs_words tbl)).
Proof.
  intros E M' T n tbl HR HT0 HT1 Hrd. unfold hs_facts, know_ok. apply Forall_forall. intros K HK.
  apply in_map_iff in HK as (i & <- & Hi). apply in_seq in Hi.
  rewrite (AsanHeapSort.hs_words_length n tbl HR) in Hi.
  destruct (AsanHeapSort.hs_word_read SEGS M' T n tbl i HR HT0 HT1 Hrd ltac:(lia)) as [Hr Hw].
  assert (Hest : estart E (SA (ELit 0) (T + 8 * Z.of_nat i)) = T + 8 * Z.of_nat i).
  { unfold estart. cbn [a_base a_off edenot]. rewrite u_lit64. change (0 mod two64) with 0. lia. }
  cbn [kentry_ok]. split; [lia|]. split.
  - unfold flat. rewrite Hest. lia.
  - rewrite adenot_SA, Hest. cbn [edenot]. exact Hr.
Qed.

Lemma kwidx_fold : forall T L k0 l t,
  (forall K, In K l -> In K k0) ->
  (forall q w v, tget q t = Some (w, v) ->
     exists v0, In (KWord (SA (ELit 0) (T + Zpos q - 1)) w (ELit v0)) k0 /\ v = v0 mod two64 /\ T <= T + Zpos q - 1 < T + L) ->
  forall q w v, tget q (fold_left (fun t K => match K with
                        | KWord (SA (ELit 0) a) w (ELit v) =>
                            if (Z.leb T a && Z.ltb a (T + L))%bool then tset (Z.to_pos (a - T + 1)) (w, v mod two64) t else t
                        | _ => t
                        end) l t) = Some (w, v) ->
     exists v0, In (KWord (SA (ELit 0) (T + Zpos q - 1)) w (ELit v0)) k0 /\ v = v0 mod two64 /\ T <= T + Zpos q - 1 < T + L.
Proof.
  intros T L k0 l. induction l as [|K l IH]; intros t Hsub Ht; [exact Ht|].
  cbn [fold_left]. apply IH; [intros K' HK'; apply Hsub; right; exact HK'|].
  intros q w v Hq.
  destruct K as [[b o] wd e| | | | | | | | |]; try exact (Ht q w v Hq).
  destruct b as [z| | | | | | |]; try exact (Ht q w v Hq).
  destruct z; try exact (Ht q w v Hq).
  destruct e as [v1| | | | | | |]; try exact (Ht q w v Hq).
  destruct (Z.leb T o && Z.ltb o (T + L))%bool eqn:Hc; [|exact (Ht q w v Hq)].
  apply andb_prop in Hc as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
  destruct (Pos.eq_dec q (Z.to_pos (o - T + 1))) as [->|Hne].
  - rewrite tget_tset_same in Hq. injection Hq as <- <-.
    exists v1. rewrite Z2Pos.id by lia. replace (T + (o - T + 1) - 1) with o by lia.
    split; [apply Hsub; left; reflexivity | split; [reflexivity | lia]].
  - rewrite tget_tset_other in Hq by congruence. exact (Ht q w v Hq).
Qed.

Lemma kwidx_sound : forall T L k q w v, tget q (kwidx T L k) = Some (w, v) ->
  exists v0, In (KWord (SA (ELit 0) (T + Zpos q - 1)) w (ELit v0)) k /\ v = v0 mod two64 /\ T <= T + Zpos q - 1 < T + L.
Proof.
  intros T L k q w v H. unfold kwidx in H. refine (kwidx_fold T L k k TEmpty _ _ q w v H).
  - intros K HK. exact HK.
  - intros q' w' v' Hq'. destruct q'; discriminate Hq'.
Qed.

Lemma nth_Z_to_le_bytes : forall n z d, (d < n)%nat ->
  nth d (Z_to_le_bytes n z) (Z_to_bv 8 0) = Z_to_bv 8 (Z.shiftr z (8 * Z.of_nat d)).
Proof.
  induction n as [|n IH]; intros z d Hd; [lia|]. cbn [Z_to_le_bytes].
  destruct d as [|d]; cbn [nth].
  - rewrite Z.mul_0_r, Z.shiftr_0_r. reflexivity.
  - rewrite IH by lia. rewrite Z.shiftr_shiftr by lia. f_equal. f_equal. lia.
Qed.

Lemma idx_byte_go_sound : forall E M k T L j d b,
  know_ok SEGS E M k -> 0 <= T -> T + L <= 2 ^ 64 -> 0 <= j ->
  idx_byte_go (kwidx T L k) j d = Some b ->
  rdn SEGS M (Z_to_bv 64 (T + j)) 1 = Some [Z_to_bv 8 b] /\ 0 <= b < 256.
Proof.
  intros E M k T L j d b HK HT0 HT1 Hj. induction d as [|d IH]; intros H; [discriminate H|].
  cbn [idx_byte_go] in H.
  destruct (Z.leb (Z.of_nat d) j) eqn:Hdj; [|exact (IH H)]. apply Z.leb_le in Hdj.
  destruct (tget (Z.to_pos (j - Z.of_nat d + 1)) (kwidx T L k)) as [[w v]|] eqn:Hg; [|exact (IH H)].
  destruct (Nat.ltb d w) eqn:Hdw; [|exact (IH H)]. apply Nat.ltb_lt in Hdw. injection H as <-.
  destruct (kwidx_sound T L k _ w v Hg) as (v0 & Hin & Ev & Hr). rewrite Z2Pos.id in Hin, Hr by lia.
  set (a := T + (j - Z.of_nat d + 1) - 1) in *.
  pose proof (proj1 (Forall_forall _ _) HK _ Hin) as HKK. cbn [kentry_ok] in HKK. destruct HKK as (Hw8 & Hfl & Hrd).
  assert (Hest : estart E (SA (ELit 0) a) = a).
  { unfold estart. cbn [a_base a_off edenot]. rewrite u_lit64. change (0 mod two64) with 0. lia. }
  rewrite adenot_SA, Hest in Hrd. unfold flat in Hfl. rewrite Hest in Hfl.
  pose proof (rdn_nth SEGS M w (Z_to_bv 64 a) _ d ltac:(rewrite u64_lit by lia; lia) Hrd Hdw) as H1.
  rewrite u64_lit in H1 by lia. replace (a + Z.of_nat d) with (T + j) in H1 by (unfold a; lia).
  rewrite H1. cbn [edenot]. unfold word_to_le_bytes. rewrite nth_Z_to_le_bytes by exact Hdw. rewrite u_lit64.
  split.
  - f_equal. f_equal. rewrite Ev. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with (2 ^ 8).
    change 255 with (Z.ones 8). rewrite Z.land_ones by lia. rewrite Z.mod_mod by lia. reflexivity.
  - change 255 with (Z.ones 8). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (Z.shiftr v (8 * Z.of_nat d)) (2 ^ 8) ltac:(lia)). lia.
Qed.

Lemma nth_map_lt : forall {X Y} (f : X -> Y) l j (dA : X) (dB : Y), (j < length l)%nat -> nth j (map f l) dB = f (nth j l dA).
Proof. intros X Y f l j dA dB H. rewrite (nth_indep (map f l) dB (f dA)) by (rewrite length_map; lia). apply map_nth. Qed.

Lemma hs_table_sound : forall E M k T L tz,
  know_ok SEGS E M k -> hs_table SEGS k T L = Some tz -> 0 <= T -> 0 <= L -> T + L <= 2 ^ 64 ->
  length tz = Z.to_nat L /\ AsanHeapSort.bytes_ok tz
  /\ forall j, 0 <= j < L -> rdn SEGS M (Z_to_bv 64 (T + j)) 1 = Some [Z_to_bv 8 (nth (Z.to_nat j) tz 0)].
Proof.
  intros E M k T L tz HK H HT0 HL HT1. unfold hs_table in H.
  set (g := fun j : nat => match idx_byte_go (kwidx T L k) (Z.of_nat j) 8 with
                           | Some b => Some b
                           | None => know_byte_lit SEGS k (ELit 0) (T + Z.of_nat j)
                           end) in H.
  destruct (forallb (fun o : option Z => match o with Some _ => true | None => false end) (map g (seq 0 (Z.to_nat L)))) eqn:Hall; [|discriminate].
  injection H as <-. rewrite forallb_forall in Hall.
  assert (G : forall j, (j < Z.to_nat L)%nat -> exists b, g j = Some b /\ rdn SEGS M (Z_to_bv 64 (T + Z.of_nat j)) 1 = Some [Z_to_bv 8 b] /\ 0 <= b < 256).
  { intros j Hj. specialize (Hall (g j) ltac:(apply in_map; apply in_seq; lia)).
    destruct (g j) as [b|] eqn:Hgj; [|discriminate Hall]. exists b. split; [reflexivity|].
    unfold g in Hgj. destruct (idx_byte_go (kwidx T L k) (Z.of_nat j) 8) as [b'|] eqn:Hi.
    - injection Hgj as <-. exact (idx_byte_go_sound E M k T L (Z.of_nat j) 8 b' HK HT0 HT1 ltac:(lia) Hi).
    - assert (Hfl : flat E (SA (ELit 0) (T + Z.of_nat j)) 1).
      { unfold flat, estart. cbn [a_base a_off edenot]. rewrite u_lit64. change (0 mod two64) with 0. lia. }
      destruct (know_byte_lit_sound SEGS E M k (ELit 0) (T + Z.of_nat j) b HK Hgj Hfl) as [Hr Hb].
      rewrite adenot_SA in Hr. unfold estart in Hr. cbn [a_base a_off edenot] in Hr. rewrite u_lit64 in Hr.
      change (0 mod two64) with 0 in Hr. rewrite Z.add_0_l in Hr. split; [exact Hr | exact Hb]. }
  split; [rewrite length_map, length_map, length_seq; reflexivity|]. split.
  - apply Forall_forall. intros z Hz. apply in_map_iff in Hz as (o & <- & Ho). apply in_map_iff in Ho as (j & <- & Hj). apply in_seq in Hj.
    destruct (G j ltac:(lia)) as (b & Eb & _ & Rb). rewrite Eb. exact Rb.
  - intros j Hj. destruct (G (Z.to_nat j) ltac:(lia)) as (b & Eb & Hr & _).
    rewrite (nth_map_lt _ _ _ None) by (rewrite !length_map, length_seq; lia).
    rewrite (nth_map_lt g _ _ 0%nat) by (rewrite length_seq; lia).
    rewrite seq_nth by lia. cbn [Nat.add]. rewrite Eb. rewrite Z2Nat.id in Hr by lia. exact Hr.
Qed.

Lemma summary_hsort_sound :
  AsanHeapSort.hsort_spec SEGS (x_hsort A) ->
  node1_stmt SEGS VSEGS A nx0 LIMIT SINV argH FS0 always (fun cs => summary_hsort SEGS A nx0 cs).
Proof.
  intros SUM cs cs' E R FULL model T0 HC _ Hn Hk.
  pose proof HC as HKN. apply co_know in HKN.
  set (M := MR E cs model FULL) in *.
  unfold summary_hsort in Hn.
  destruct (Z.eqb (pc cs) (x_hsort A)) eqn:Hpc; [|discriminate]. cbn [negb] in Hn. apply Z.eqb_eq in Hpc.
  destruct (reg_lit cs 10) as [T|] eqn:H10; [|discriminate].
  destruct (reg_lit cs 11) as [n|] eqn:H11; [|discriminate].
  destruct (ret_lit cs) as [ret|] eqn:Hret; [|discriminate].
  match type of Hn with (if ?c then _ else _) = _ => destruct c eqn:Hcond; [|discriminate] end.
  repeat match type of Hcond with (_ && _)%bool = true => apply andb_prop in Hcond as [Hcond ?X] end.
  apply Z.leb_le in Hcond.
  repeat match goal with
         | Hl : Z.leb _ _ = true |- _ => apply Z.leb_le in Hl
         | Hl : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in Hl end.
  match goal with Hl : kwritable_x _ _ _ _ _ = true |- _ => rename Hl into Hwr end.
  destruct (hs_table SEGS (kn cs) T (16 * n)) as [tz|] eqn:Hkb; [|discriminate].
  match type of Hn with (match ?r with Some _ => _ | None => _ end) = _ => destruct r as [st'|] eqn:Hrun; [|discriminate] end.
  destruct (Z.eqb (AsanHeapSortDef.z_pc st') ret) eqn:Hzp; [|discriminate]. apply Z.eqb_eq in Hzp.

  destruct (w_reg_lit_sound E cs R FULL model 10 T HC ltac:(lia) H10) as [R10 HT].
  destruct (w_reg_lit_sound E cs R FULL model 11 n HC ltac:(lia) H11) as [R11 HnR].
  destruct (ret_lit_sound E cs R FULL model ret HC Hret) as (R1 & Hrok & Hretr).
  unfold two64 in HT, HnR, Hretr.
  destruct (kwritable_x_sound SEGS E M (kn cs) (kn cs) (ELit 0) T (ELit (16 * n)) HKN HKN Hwr) as (Wst & Wlo & Whi).
  assert (Hest : estart E (SA (ELit 0) T) = T).
  { unfold estart. cbn [a_base a_off edenot]. rewrite u_lit64. change (0 mod two64) with 0. lia. }
  assert (Hlen : elenZ E (ELit (16 * n)) = 16 * n).
  { unfold elenZ. cbn [edenot]. rewrite u_lit64. apply Z.mod_small. rewrite Hest in Whi. unfold elenZ in Whi. cbn [edenot] in Whi. rewrite u_lit64 in Whi.
    unfold two64. pose proof (Z.mod_pos_bound (16 * n) (2 ^ 64) ltac:(lia)). lia. }
  rewrite Hest in Wst, Wlo, Whi. rewrite Hlen in Wst, Whi.

  destruct (hs_table_sound E M (kn cs) T (16 * n) tz HKN Hkb ltac:(lia) ltac:(lia) Whi) as (Hlz & Hok & Hrd0).
  set (nn := Z.to_nat n).
  assert (Enn : Z.of_nat nn = n) by (unfold nn; lia).
  assert (Hlz' : length tz = (16 * nn)%nat) by (rewrite Hlz; unfold nn; lia).
  assert (Hrd : forall j, 0 <= j < 16 * Z.of_nat nn -> rdn SEGS M (Z_to_bv 64 (T + j)) 1 = Some [Z_to_bv 8 (nth (Z.to_nat j) tz 0)]).
  { intros j Hj. apply Hrd0. lia. }
  assert (Hst : forall d m, 0 <= d -> d + Z.of_nat m <= 16 * Z.of_nat nn -> RiscvSemantics.store_ok SEGS M (Z_to_bv 64 (T + d)) m = true).
  { intros d m Hd Hm.
    pose proof HULL_ok as HU. unfold hull_okP, KHI in HU.
    assert (U1 : bv_unsigned (Z_to_bv 64 T) = T) by (apply u64_lit; lia).
    assert (U2 : bv_unsigned (Z_to_bv 64 (T + d)) = T + d) by (apply u64_lit; lia).
    apply (store_ok_sub M (Z_to_bv 64 T) (Z.to_nat (16 * n)) (Z_to_bv 64 (T + d)) m).
    - rewrite U1. lia.
    - apply Wst. lia.
    - rewrite U1, U2. lia.
    - rewrite U1, U2. lia. }
  rewrite <- Enn in Hrun at 1. fold nn in Hrun.
  destruct (SUM T nn M R (seg_rom SEGS) ret tz HS_FUEL st' ltac:(lia) ltac:(lia) ltac:(lia) R1 R10 ltac:(rewrite Enn; exact R11)
               Hlz' Hok Hrd Hst Hrun) as (regs' & M' & Hms & Hkept & HRC & Hrd' & Hfr & Hgr).
  eapply (call_node_sound cs cs' E R FULL model T0 ret None _ regs' M' HC Hn).
  - rewrite Hpc. rewrite Hzp in Hms. exact Hms.
  - intros r Hr0 Hnin. apply Hkept. intros Hin. apply Hnin. apply hs_dsts_saved. exact Hin.
  - exact I.
  - apply Forall_app. split.
    + apply (hs_facts_sound E M' T nn); [exact HRC | lia | lia | exact Hrd'].
    + eapply w_know_ok_havoc; [apply kimg_cut_sound; exact HKN | | exact Hgr].
      intros x Hx. rewrite Hest, Hlen in Hx. apply Hfr. rewrite Enn. lia.
  - exact Hk.
Qed.

Theorem node_x_sound_XHeapSort :
  AsanHeapSort.hsort_spec SEGS (x_hsort A) -> x_stmt SEGS VSEGS A nx0 LIMIT rz SINV argH FS0 XHeapSort.
Proof. intros SUM args. exact (summary_hsort_sound SUM). Qed.

End Sound.

End APSX.
