(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the plan invariant cs_ok lets the reserved list carry the vDSO pair after the image's reservations and gains four facts: the allocation ceiling at or below the allocation top, mappings clear of the reserved list, the vDSO pair kept reserved, and the channel's reader bit set; the checker and x_stmt take the run's CONFIG_RSEQ flag rz; adds munmap2_stmt; taken in part from projects/simdjson/fuzz_ondemand/proofs/lib/AS/AsanPlanSound.v, 51 lines within its lines 27-4992. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanPlanSound.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 89 of its 4751 lines of code are new or changed and 179 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 5 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import
  PropExec CatExec CatSim SeqExec StoreOk ShapeAlg DivergeSim SpinAlg AgentLib
  AsanAcct AsanAcctShape AsanPlacement BackingAlgebra.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import AxSymExec3 AxSymExec3Sound AxSymRun3 AsanPlan.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import LiaFastAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_AsanPlanSound () := KReplay.lz_vm "#%GBI:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit2AS:AxSymExec33AX23env00!szq4expr00C!s{p8expr_indI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic2eq!s@49Datatypes4prod!t}d8AsanPlan2AP5deandK!t?A1!ty83and00C56Stdlib6ZArith6BinInt1Z2leK!uv?!s{92ex00C45stdpp9bitvector;definitions;bv_unsigned!t0>N02!sD=8positive!sKI3!y7q6edenot!vY<6modulo!sF<3sub!sC=pow!w?@2K!|Qv1C!x<77f_equal!sC86eq_i!z:4!yr-1!zU=list01I4!uz&9micromega:ZM!s1';!v7%!uW$!|b?!sr$0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eK!#3\/!u@3uni!t\?4ki!vt%!tXK!sQ77EnvRing5PE!xf$!stD3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!yp:2eq!#4%3!t\-bool00K!sFA1!tZA=!tZ0C!yQ<4f!{e;2ex!vx8!yl35!|g88!|g%_r!#3&;9mod_smallC9!#9A`PropExec9u64_range!tC<7sub_0_r!wC<3nat00!#4Lv2I4ELinuxProcessSemantics5Riscv5Instr5aluop!tOy3K!tOM1!#8%<addC!zY<and!#8d=eqb!#:cp5two64!t?<4log2!t]=leb!#<gF!|x79SatDivModCZ_mod_nonneg!s,&!tA<>pow_pos!sNC2lt!#@$74True!#@~=:pow!t&&!#:VA2K!#:VL2!#6^C5Psatz06!sOK2K!}6@!sEB1!u2N1!#<B?3!sD@2!#5TE8!#:=D!uD=6option!t78!sk23C!}s@3Sem5alu!{s>7div_mod!#7U73!#D9>3mul!sC=div!sC<=mod!{V$bou!#>s=:comparison!#;>=!sL/2K!|,=1!#9Fa9LiaFastAS9zify_done!z0N3!{kK4!xd>3Pol!#ER-!#Gi5!t6L5!sOK7!{VF7!ziE7!t>D3Op2!#C_F5!spI5!spE4!uQF3!#6q75False!#RNc?!#:W+Sound4AX2S7u_add64!#=/M2!sRN!#>/N!tRO5!sRN6!sRN7!sRN8!sRN9!sRN:!#@j;9andb_prop!#S:<eqb_eq!sF=leb_l!#Et<;log2!#>ZB6mod!sk?=mod_neg!#6r$!sM+5!{Z$8PreOmega1Z;div_0_r_ext!sL>mod!sL4!#BF4and!#Y#@7Z_to_bv!}>F1!|yw=land_highmask!~'zlit64!#3/znd64!#OzA!#YLw4!#K~Gmul!#K~z5!s{w6!s{w7!s{w8I!#e@l3acs00!#AVb!tt$Run39env_agree!#g4m=pairs_vars_lt!#h5na_vis!#O3'!#=u$HFunctionalExtens!s1$ityIf!s?+_e!s@0C;!ta`=!ta'!~=$3APS5!s0$8in_allow!#9x;8list_ind!u:-ists4List7forallb!vOn<expr!wO+!#NQ;fs!sC>sn!#V+<3orb!uA8exists!uAc!w/52uE!#Ud=tb!xHz5sh_lo!t'~hiI!#<k?2bv!#qgo:shadow_off!#[Q<neg!xL,4Bool!s'$8negb_!xh/!sB,9!sB$and!sC7?!sC$involutive!sI6:orb_true_r!sD6;orb_fals!sE$!#Ia59F!sC$ind!wrz=!#q&$!#61$'I!#UmB!#y^q6kentry!#L9yknow_ok!y|n>disj_side_fact!#Y<C!#Dfw6estart!#=op5saddr!u#y5elenZ!wMn4xlo2!#f5p:base!#kp$K!{Ix6!uvoesu!#<Dn5eaddz!xiw9!ut%_ok!#4ny:xlo2!#u-$!u6w@!y,,!t3h!}+3mkAlu!#8g'!#>?%4ZdivAZplus_mod_idemp_r!#5zwu_sub!#P0x;!uS$_!$'Z$!#No?7Prelude5bvmap!#OC:?!s<25State5Model00I!#@Zycs_ok!#@9o;node_shdisj!s}n?!s}-_ref!#;=n!t%/eq!~%z7co_know!t,z2Mr!v1n2kn!~iq9split_li!#Pnn9!#G<'!t{q6ealign!txn6flat_x!sxn:shd_end!#D0d!us2>ranges_apar!u%q6add_kn!#?gx8!{dopcK!stm3acs!#EPc!#@^/mk_ss!xdq4s_pc!trn4a!tqt6s_regs!#X'<app!t@tnex!#4`n6a_maps!sxn7a_totsz!yvoa_ylo!trqeager!syqghos!wbo8a_abytes!viqbrk!|fqfd!ukqtidset!#?}y<cs_ok_set_kn!#VO+!#bZ$7ListDef6Forall0!#RSq3xhi!sxq7lin_ge!#Znw9xhi!#OP|=!u0&!t0}6xt_den!t%w:!#`T%li!ze|!#B~$!v<&!#Tzyu_of_sp!#G&d!vC8D!#C>0!uA%!$X|8or00!#eGz!#Ha'_val!t3z!#In'!$#=w<!#It$!xz&!$+C;divid!$+C<<!sF%_trans!tuw>pow2_!t4&le!$FqBdiv!$Fq0!$+FE6!$@%Au!xO{3up!$A+9if!#UPn6ksubst!#ldp!#h:%!$f$3Peano2l!$J+>6of_nat!$Sej3rd!#Tuq6a!#^-$!wIna!wI$C!#^TI>Riscv!sE+@word_to_le_!#CBr6e!th&!zF67and!#te}<!tI%!#b;%!#7Py!x9%_!wF&!#v~zstar!t3+!#5]u4flat!#VQx1!s}y2!#Qx;6length!}iq2ebC!#HF93nth!#4:<to_n!vy{3!s}y4!s}y5!#4LY8store_ok!tey7!$p/8or!$p/;2or!$p-3!s@,2!tuy9!s}y:!$<Tm4amap!#=H-!#QV8!#G[z7hole_ok!}^<map!#:wnmsubst!#T<B!$wC,7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&>iff_Tran!$f1$!t9??eq_proper_proxy!$9w6?!u&%_cons_i!$5;-!sv5N!u1%sym_co!u2W?Equivalence_PER!sXFiff_e!s\,!tm@Reflexive_partial_app!tm>!sa,:respectful!sM5>!sM+_Prop@and_iff!t#HFr!tb,!wP0!sY=I!sY,!sc0!s\7!vM3=iff_!u}+!{`n7am_bas!syo9mkind_!$p7d!tv3kind!#nDm5!tv$06!|L72I!#uBoam_le!sxo3KHIK!#8<r1!$Ndofd!#8l{6fds!$=>p6f!#RU$!$,`O7FdE!$?t%!$-@Pm_fds!#<$zfds_st!|7o!x:$1!uZK2Fs4path!uVz4fds!$g;;!wnB2!u:N9fs_lookup!xKQ4m_f!xJ{4flen!#Fa13Nat3ad!#S~z5chunk!ycs2!x/Z6!tWs3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.

Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope Z_scope.

Module APS.
Import AX2. Import AX2S. Import AP.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition uE (E : env) (e : expr) : Z := bv_unsigned (edenot E e).

Definition pagedown (z : Z) : Z := z / 4096 * 4096.
Definition pageup (z : Z) : Z := (z + 4095) / 4096 * 4096.

Lemma pagedown_le : forall z, pagedown z <= z.
Proof. intros z. unfold pagedown. Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia. Qed.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Lemma pageup_ge : forall z, z <= pageup z.
Proof. intros z. unfold pageup. lia. Qed.
Lemma pagedown_mod : forall z, pagedown z mod 4096 = 0.
Proof. intros z. unfold pagedown. rewrite Z.mod_mul. reflexivity. lia. Qed.
Lemma pageup_mod : forall z, pageup z mod 4096 = 0.
Proof. intros z. unfold pageup. apply Z.mod_mul. lia. Qed.
Lemma pageup_minus_pagedown : forall a b, a <= b -> pageup b - pagedown a <= b - a + 8192.
Proof. intros a b H. unfold pageup, pagedown. lia. Qed.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition in_ivs (z : Z) (l : list (word * word)) : bool :=
  existsb (fun iv => (bv_unsigned (fst iv) <=? z) && (z <? bv_unsigned (fst iv) + bv_unsigned (snd iv)))%bool l.

Definition in_hull (A : atable) (z : Z) : bool := ((img_lo A <=? z) && (z <? img_hi A))%bool.

Lemma alloc_top_lt64 : forall h, alloc_top h < 2 ^ 64.
Proof. intros h. unfold alloc_top, stack_max_size. pose proof (bv_unsigned_in_range 64 (vm_init_sp h)) as R. unfold bv_modulus in R. lia. Qed.

Definition iv_disjoint (p q : word * word) : Prop :=
  bv_unsigned (fst p) + bv_unsigned (snd p) <= bv_unsigned (fst q)
  \/ bv_unsigned (fst q) + bv_unsigned (snd q) <= bv_unsigned (fst p).
Inductive seps : list (word * word) -> Prop :=
| seps_nil : seps []
| seps_cons : forall p l, Forall (iv_disjoint p) l -> seps l -> seps (p :: l).

Fixpoint sum_sizes (l : list (word * word)) : Z :=
  match l with [] => 0 | iv :: r => bv_unsigned (snd iv) + sum_sizes r end.

Definition cfg_of (SEGS : list Segment) (R : bvmap 5 word) (p : Z) (M : word -> option byte) (model : Model) : config :=
  mkCfg (mkst R (Z_to_bv 64 p) M (seg_rom SEGS)) model.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Lemma bytes_le_to_Z_cons : forall (b : byte) bs,
  bytes_le_to_Z (b :: bs) = bv_unsigned b + bytes_le_to_Z bs * 256.
Proof.
  intros b bs. cbn [bytes_le_to_Z]. pose proof (u8_range b) as Hb. pose proof (bytes_le_to_Z_nonneg bs) as Hr.
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
  rewrite <- Z.lxor_lor.
  - rewrite Z.add_nocarry_lxor; [reflexivity|].
    apply Z.bits_inj'; intros i Hi; rewrite Z.land_spec, Z.bits_0.
    destruct (Z.lt_ge_cases i 8) as [Hi8|Hi8].
    + change 256 with (2 ^ 8). rewrite Z.mul_pow2_bits_low by lia. apply andb_false_r.
    + rewrite (Z_testbit_high 8 (bv_unsigned b) i) by lia. reflexivity.
  - apply Z.bits_inj'; intros i Hi; rewrite Z.land_spec, Z.bits_0.
    destruct (Z.lt_ge_cases i 8) as [Hi8|Hi8].
    + change 256 with (2 ^ 8). rewrite Z.mul_pow2_bits_low by lia. apply andb_false_r.
    + rewrite (Z_testbit_high 8 (bv_unsigned b) i) by lia. reflexivity.
Qed.

Lemma Z_to_le_bytes_to_Z : forall bs, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|].
  cbn [length Z_to_le_bytes]. rewrite bytes_le_to_Z_cons.
  pose proof (u8_range b) as Hb. pose proof (bytes_le_to_Z_nonneg bs) as Hr.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. lia.
  - rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    replace ((bv_unsigned b + bytes_le_to_Z bs * 256) / 256) with (bytes_le_to_Z bs) by lia. exact IH.
Qed.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Sound.
Variable SEGS : list Segment.
(* SEGS is the checker's list (the image's LOAD segments): the checker, the
   sym-exec, the restricted step and every memory fact read it.  The run reads SEGSr = SEGS ++ VSEGS (Run.run_segments:
   VSEGS = vdso_segments (in_kernel inp) sp mbase); a step over SEGS lifts to SEGSr by first match, VSEGS not executable *)
Variable VSEGS : list Segment.
Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.
#[local] Notation SEGSr := (SEGS ++ VSEGS).
Variable IT : itab.
Hypothesis IT_ok : itab_sound SEGS IT.
Variable A : atable.
Variable nx0 : nat.
Variable LIMIT : Z.
Variable rz : Z.
Variable HS : nat -> option acs.

Variable XN : nat -> list expr -> acs -> option acs.
Variable XE : nat -> list expr -> acs -> option (Z * list spiece * acs).
Variable XB : nat -> list expr -> acs -> option (acs * acs).

Hypothesis SEGS_wx : wx_segs_nowrap SEGS.
Hypothesis SEGS_in_hull : forall a : word, in_hull A (bv_unsigned a) = false -> find_segment SEGS (bv_unsigned a) 1 = None.

Definition res_len_ok : Prop := length (segments_reserved SEGS) = n_res A.
Definition hull_ok : Prop := 0 <= img_lo A /\ img_lo A mod 4096 = 0 /\ img_hi A mod 4096 = 0 /\ img_hi A <= KHI.
Definition shadow_ok : Prop := 0 <= shadow_off A <= 2 ^ 47.
Hypothesis RES_len : res_len_ok.
Hypothesis RES_hull : Forall (fun iv => img_lo A <= bv_unsigned (fst iv) /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= img_hi A) (segments_reserved SEGS).
Hypothesis HULL_ok : hull_ok.
Hypothesis SHADOW_ok : shadow_ok.

Variable SINV : env -> (word -> option byte) -> Prop.
Variable argH : env -> word -> bool.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Hypothesis argH_agree : forall E E' (a : word), env_agree nx0 E E' -> argH E a = argH E' a.
Hypothesis SINV_frame : forall E M M', (forall a, argH E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
Hypothesis SINV_agree : forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M.

Variable HOLES : nat -> env -> Fs.Fs -> TSet.
Hypothesis HOLES_agree : forall h E E' fs, env_agree nx0 E E' -> HOLES h E fs = HOLES h E' fs.
Hypothesis HOLES_nil : forall h E fs, HOLES h E fs [].

Variable FS0 : Fs.Fs.

Variable KC : nat.

Definition resx_entry_ok (iv : word * word) : Prop :=
  0 < bv_unsigned (snd iv)
  /\ bv_unsigned (fst iv) mod 4096 = 0
  /\ bv_unsigned (snd iv) mod 4096 = 0
  /\ img_hi A <= bv_unsigned (fst iv)
  /\ KHI + 4096 <= bv_unsigned (fst iv)
  /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= 2 ^ 47.

#[local] Notation CHECK := (AP.check SEGS IT A nx0 LIMIT rz XN XE XB HS KC).

#[local] Notation cfg := (cfg_of SEGSr).

Definition Wz (fd : Z) (bs : list Z) : list event := map (fun z => WriteEv (Z_to_bv 64 fd) (Z_to_bv 8 z)) bs.

Definition piece_den (E : env) (p : spiece) : list byte :=
  match p with SPLit bs => map (Z_to_bv 8) bs | SPBlob k => eb E k end.
Definition Wp (E : env) (fd : Z) (ps : list spiece) : list event :=
  map (WriteEv (Z_to_bv 64 fd)) (flat_map (piece_den E) ps).

Fixpoint sd (D : TSet) (E : env) (fs : Fs.Fs) (s : shape) : TSet :=
  match s with
  | SNil => t_nil
  | SExit c => t_exit (Z_to_bv 64 c) fs
  | SEmitP fd ps s' => t_emit (Wp E fd ps) (sd D E fs s')
  | SAlt2 a b => t_alt2 (sd D E fs a) (sd D E fs b)
  | SCase e mid s1 s2 => if (bv_unsigned (edenot E e) <=? mid)%Z then sd D E fs s1 else sd D E fs s2
  | SHole h => HOLES h E fs
  | SNext => D
  end.

Definition sh_lo (E : env) (p : expr * expr) : Z := shadow_off A + uE E (fst p) / 8.
Definition sh_hi (E : env) (p : expr * expr) : Z := shadow_off A + (uE E (fst p) + uE E (snd p)) / 8.

Definition allow1 (E : env) (p : expr * expr) : list (Z * Z) :=
  [(pagedown (uE E (fst p)), pageup (uE E (fst p) + uE E (snd p))); (pagedown (sh_lo E p), pageup (sh_hi E p))].
Definition allowA (E : env) (cs : acs) : list (Z * Z) := flat_map (allow1 E) (a_vis cs ++ a_ghost cs).

Definition amap_den (E : env) (m : amap) : word * word := (edenot E (am_base m), edenot E (am_len m)).

Definition in_vis (E : env) (cs : acs) (z : Z) : bool :=
  existsb (fun p => (uE E (fst p) <=? z) && (z <? uE E (fst p) + uE E (snd p)))%bool (a_vis cs).
Definition in_sh (E : env) (cs : acs) (z : Z) : bool :=
  existsb (fun p => (sh_lo E p <=? z) && (z <? sh_hi E p))%bool (a_vis cs).
Definition in_allow (E : env) (cs : acs) (z : Z) : bool := (in_vis E cs z || in_sh E cs z)%bool.

Definition in_ghost (E : env) (cs : acs) (z : Z) : bool :=
  existsb (fun p => (uE E (fst p) <=? z) && (z <? uE E (fst p) + uE E (snd p)))%bool (a_ghost cs).

Definition in_sw (z : Z) : bool := ((SW_LO <=? z) && (z <? KHI))%bool.

Definition vis (E : env) (cs : acs) (model : Model) (a : word) : bool :=
  let h := m_vmmaps model in
  let z := bv_unsigned a in
  (in_hull A z
   || (alloc_top h <=? z)
   || (in_ivs z (vm_maps h) && negb (in_ivs z (vm_noaccess h))
       && (negb (page_in_ranges (page_base a) (m_vm_lazy model)) || in_allow E cs z)))%bool.

Definition hid (E : env) (cs : acs) (model : Model) (a : word) : bool :=
  (argH E a || negb (vis E cs model a))%bool.

Definition Mr (E : env) (cs : acs) (model : Model) (FULL : word -> option byte) : word -> option byte :=
  mrestrict (hid E cs model) FULL.

Definition fds_std : list (word * FdEntry) :=
  [(Z_to_bv 64 0, FdChannel (Z_to_bv 64 0)); (Z_to_bv 64 1, FdChannel (Z_to_bv 64 1));
   (Z_to_bv 64 2, FdChannel (Z_to_bv 64 2))].

Definition CH : nat := Z.to_nat 65536.
Definition chunk (j : nat) (c : list byte) : list byte := firstn CH (skipn (CH * j) c).
Definition flen (c : list byte) : Z := Z.min (Z.of_nat (length c)) (2 ^ 26).
Definition fds3 (e : FdEntry) : list (word * FdEntry) := (Z_to_bv 64 3, e) :: fds_std.
Definition fds_ok (E : env) (f : afd) (model : Model) : Prop :=
  match f with
  | AP.FdStd => m_fds model = fds_std
  | AP.FdDir => m_fds model = fds3 State.FdDir
  | AP.FdFile k len off => exists p c,
        m_fds model = fds3 (State.FdFile p (edenot E off)) /\ fs_lookup (m_fs model) p = Some c
     /\ uE E len = flen c /\ uE E off <= uE E len
     /\ (forall j, (65536 * Z.of_nat j < 2 ^ 26)%Z -> eb E (k + j)%nat = chunk j c)
  end.

Fixpoint maps_match (E : env) (ms : list amap) (l : list (word * word)) : Prop :=
  match ms with
  | [] => l = []
  | m :: ms' =>
      if is_fog m
      then maps_match E ms' l
           \/ exists iv l', l = iv :: l' /\ bv_unsigned (snd iv) <= uE E (am_len m) /\ maps_match E ms' l'
      else exists l', l = amap_den E m :: l' /\ maps_match E ms' l'
  end.

Definition hole_ok (E : env) (ylo : Z) (l : list (word * word)) (m : amap) : Prop :=
  is_hole m = true ->
  (forall iv, In iv l -> bv_unsigned (fst iv) + bv_unsigned (snd iv) <= uE E (am_base m)
                         \/ uE E (am_base m) + uE E (am_len m) <= bv_unsigned (fst iv))
  /\ (uE E (am_base m) + uE E (am_len m) <= KHI \/ ylo <= uE E (am_base m)).
Lemma holes_mono : forall E y y' l ms,
  Forall (hole_ok E y l) ms -> y' <= y -> Forall (hole_ok E y' l) ms.
Proof using .
  intros E y y' l ms H Hy. apply Forall_forall. intros m Hm Hh.
  destruct (proj1 (Forall_forall _ _) H m Hm Hh) as [H1 H2]. split; [exact H1 | lia].
Qed.

Definition lazy_in_maps (mo : Model) : Prop :=
  forall iv, In iv (m_vm_lazy mo) -> 0 < bv_unsigned (snd iv) ->
    exists e, In e (vm_maps (m_vmmaps mo)) /\ bv_unsigned (fst e) <= bv_unsigned (fst iv)
              /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= bv_unsigned (fst e) + bv_unsigned (snd e).

Record cs_ok (E : env) (cs : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model) : Prop := CS_OK {

  co_regs  : regs_ok E (s_regs (a_ss cs)) R;
  co_log   : s_log (a_ss cs) = [];
  co_know  : know_ok SEGS E (Mr E cs model FULL) (kn cs);

  co_halt  : m_halted model = None;
  co_fds   : fds_ok E (a_fd cs) model;
  co_fs    : m_fs model = FS0;
  co_tid   : a_tidset cs = false -> m_tid model = None;
  co_res   : exists rx : list (word * word),
               vm_reserved (m_vmmaps model) = segments_reserved SEGS ++ rx
               /\ Forall resx_entry_ok rx
               /\ (length rx <= n_resx A)%nat
               /\ sum_sizes rx <= resx_bytes A
               (* the launch's ranges (the vDSO pair) lie at or above a_ylo, and
                  at least a page above KHI; so a fixed map below KHI, or a brk growth below KHI with its guard page,
                  misses them *)
               /\ Forall (fun iv => Z.max (KHI + 4096) (a_ylo cs) <= bv_unsigned (fst iv)) rx;
  co_limit : LIMIT <= vm_limit (m_vmmaps model);

  co_maps  : maps_match E (a_maps cs) (vm_maps (m_vmmaps model));
  co_holes : Forall (hole_ok E (a_ylo cs) (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model))) (a_maps cs);
  co_seps  : seps (vm_maps (m_vmmaps model));
  co_wf    : model_ivs_wf model;

  co_bounds : Forall (fun iv => 0 < bv_unsigned (snd iv)
                                /\ bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0
                                /\ 0 < bv_unsigned (fst iv)
                                /\ (bv_unsigned (fst iv) + bv_unsigned (snd iv) <= img_lo A \/ img_hi A <= bv_unsigned (fst iv))
                                /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= alloc_top (m_vmmaps model)) (vm_maps (m_vmmaps model));
  co_lazyb : Forall (fun iv => img_hi A <= bv_unsigned (fst iv)
                               /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= alloc_top (m_vmmaps model)) (m_vm_lazy model);
  co_nasub : forall z, in_ivs z (vm_noaccess (m_vmmaps model)) = true -> in_ivs z (vm_maps (m_vmmaps model)) = true;
  co_none  : Forall (fun m => am_kind m = KNONE \/ am_kind m = KNONELAZY ->
               In (amap_den E m) (vm_noaccess (m_vmmaps model))) (a_maps cs);
  co_kinds : Forall (fun m => am_kind m = KRWLAZY ->
               forall a : word, bv_unsigned (edenot E (am_base m)) <= bv_unsigned a < bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m)) ->
                 in_ivs (bv_unsigned a) (vm_noaccess (m_vmmaps model)) = false
                 /\ page_in_ranges (page_base a) (m_vm_lazy model) = true) (a_maps cs);
  co_totsz : sum_sizes (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) <= a_totsz cs;
  co_split : exists Y, a_ylo cs <= Y /\ Y mod 4096 = 0 /\ Y <= bv_unsigned (vm_mmap_base (m_vmmaps model))
                       /\ ledger_split (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) kHighMemBeg Y;
  co_brk   : vm_brk (m_vmmaps model) = edenot E (a_brk cs);
  co_sbrk  : bv_unsigned (vm_start_brk (m_vmmaps model)) <= bv_unsigned (vm_brk (m_vmmaps model));

  co_eager : eager_used model <= a_eager cs;
  co_abytes : A_bytes (allowA E cs) <= a_abytes cs;
  co_minv  : MInv (allowA E cs) model;

  co_zero  : forall a : word, hid E cs model a = true ->
               in_ivs (bv_unsigned a) (vm_maps (m_vmmaps model)) = true ->
               in_ivs (bv_unsigned a) (vm_noaccess (m_vmmaps model)) = false ->
               page_in_ranges (page_base a) (m_vm_lazy model) = true ->
               (in_ghost E cs (bv_unsigned a) = false \/ in_sw (bv_unsigned a) = true) ->
               FULL a = Some (Z_to_bv 8 0);
  co_sinv  : SINV E FULL;

  co_isp   : forall E', env_agree nx0 E E' -> bv_unsigned (vm_init_sp (m_vmmaps model)) = uE E' e_sp0
                                              /\ bv_unsigned (vm_init_sp (m_vmmaps model)) <= sp_window_hi;
  co_argh  : forall a : word, argH E a = true -> alloc_top (m_vmmaps model) <= bv_unsigned a;

  co_lazyin : lazy_in_maps model;

  co_naal : Forall (fun iv => bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0 /\ 0 < bv_unsigned (snd iv))
              (vm_noaccess (m_vmmaps model));
  (* no mapping overlaps a reservation; the launch's vDSO
     reservation is in the ledger; the channel reader (procst_channel_reader), set by the launch, written by no
     start-up step *)
  co_mres  : Forall (fun iv => Forall (iv_disjoint iv) (vm_reserved (m_vmmaps model)))
                    (vm_maps (m_vmmaps model));
  co_vdso  : incl (vdso_reserved (m_kernel model) (vdso_top (m_vmmaps model)))
                  (vm_reserved (m_vmmaps model));
  co_rdr   : m_channel_reader model = true
}.

Lemma e_band_eq : e_band = eaddz e_sp0 (-8388608).
Proof using . reflexivity. Qed.

Lemma cs_isp : forall E cs R FULL model, cs_ok E cs R FULL model ->
  bv_unsigned (vm_init_sp (m_vmmaps model)) = uE E e_sp0
  /\ sp_window_lo <= bv_unsigned (vm_init_sp (m_vmmaps model)) <= sp_window_hi.
Proof using .
  intros E cs R FULL model HC.
  destruct (co_isp _ _ _ _ _ HC E (conj (fun n _ => eq_refl) eq_refl)) as [H1 H2].
  pose proof (proj2 (proj2 (proj2 (co_wf _ _ _ _ _ HC)))) as H3. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS.AsanCeil.init_sp_ok in H3.
  split; [exact H1 | lia].
Qed.

Lemma band_alloc_top : forall E cs R FULL model, cs_ok E cs R FULL model ->
  uE E e_band = alloc_top (m_vmmaps model).
Proof using .
  intros E cs R FULL model HC. destruct (cs_isp E cs R FULL model HC) as [Hsp [Hlo Hhi]].
  unfold uE. rewrite e_band_eq. unfold eaddz. rewrite mkAlu_denot, edenot_lit, u_add64, u_lit64.
  fold (uE E e_sp0). rewrite <- Hsp. unfold alloc_top, stack_max_size, sp_window_lo, sp_window_hi in *.
  change ((-8388608) mod two64) with 18446744073701163008.
  replace (bv_unsigned (vm_init_sp (m_vmmaps model)) + 18446744073701163008)
    with ((bv_unsigned (vm_init_sp (m_vmmaps model)) - 8388608) + 1 * 2 ^ 64) by lia.
  rewrite Z_mod_plus_full. apply Z.mod_small. lia.
Qed.

Lemma alloc_top_cs : forall E cs R FULL model, cs_ok E cs R FULL model ->
  CEIL <= alloc_top (m_vmmaps model) <= ATOPMAX.
Proof using .
  intros E cs R FULL model HC. destruct (cs_isp E cs R FULL model HC) as [_ [Hlo Hhi]].
  unfold alloc_top, stack_max_size, CEIL, ATOPMAX, sp_window_lo, sp_window_hi in *. lia.
Qed.

Lemma A_wf_allowA : forall E cs, A_wf (allowA E cs).
Proof using HS KC XB XE XN.
  intros E cs. unfold A_wf, allowA. apply Forall_forall. intros iv Hin.
  apply in_flat_map in Hin as [p [_ Hin]]. unfold allow1 in Hin.
  pose proof (u64_range (edenot E (snd p))) as Hn. pose proof (u64_range (edenot E (fst p))) as Hb.
  destruct Hin as [<-|[<-|[]]]; cbn [fst snd]; unfold page_size.
  - pose proof (pagedown_le (uE E (fst p))). pose proof (pageup_ge (uE E (fst p) + uE E (snd p))). unfold uE in *.
    split; [lia|]. split; [apply pagedown_mod | apply pageup_mod].
  - pose proof (pagedown_le (sh_lo E p)). pose proof (pageup_ge (sh_hi E p)). unfold sh_lo, sh_hi, uE in *.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    split; [lia|]. split; [apply pagedown_mod | apply pageup_mod].
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma page_base_le : forall a : word, bv_unsigned (page_base a) <= bv_unsigned a
                                       /\ bv_unsigned a < bv_unsigned (page_base a) + 4096
                                       /\ bv_unsigned (page_base a) mod 4096 = 0.
Proof using HS KC XB XE XN.
  intros a. unfold page_base, page_base_of, page_size. pose proof (u64_range a) as Ha.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
  assert (H : 0 <= bv_unsigned a / 4096 * 4096 <= bv_unsigned a) by lia.
  rewrite u64_lit by lia. split; [lia|]. split; [lia|]. rewrite Z.mod_mul by lia. reflexivity.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma page_in_ranges_bounds : forall (a : word) l lo hi,
  Forall (fun iv => lo <= bv_unsigned (fst iv) /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= hi) l ->
  page_in_ranges (page_base a) l = true ->
  lo <= bv_unsigned a /\ bv_unsigned a + 1 <= hi + 4095.
Proof using HS KC XB XE XN.
  intros a l lo hi Hl Hp. unfold page_in_ranges in Hp. apply existsb_exists in Hp as [iv [Hin Hb]].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  pose proof (proj1 (Forall_forall _ _) Hl iv Hin) as [L1 L2].
  pose proof (page_base_le a) as (P1 & P2 & P3). unfold page_size in H2. lia.
Qed.

Lemma page_in_ranges_in : forall (a : word) l,
  page_in_ranges (page_base a) l = true ->
  exists iv, In iv l /\ bv_unsigned (fst iv) <= bv_unsigned a < bv_unsigned (fst iv) + bv_unsigned (snd iv).
Proof using HS KC XB XE XN.
  intros a l Hp. unfold page_in_ranges in Hp. apply existsb_exists in Hp as [iv [Hin Hb]].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  exists iv. split; [exact Hin|]. pose proof (page_base_le a) as (P1 & P2 & P3). unfold page_size in H2. lia.
Qed.

Lemma lazy_cover_cs : forall E cs R FULL model,
  cs_ok E cs R FULL model -> lazy_cover (hid E cs model) (m_vm_lazy model) (allowA E cs).
Proof using HS HULL_ok KC XB XE XN.
  intros E cs R FULL model HC w Hlz Hh. unfold hid in Hh. apply orb_false_iff in Hh as [Ha Hv].
  apply negb_false_iff in Hv. unfold vis in Hv.
  destruct (page_in_ranges_in w _ Hlz) as (iv0 & Hin0 & Hw).
  pose proof (proj1 (Forall_forall _ _) (co_lazyb _ _ _ _ _ HC) iv0 Hin0) as [L1 L2].
  pose proof HULL_ok as HU; unfold hull_ok in HU; destruct HU as (H0 & H1 & H2 & H3).
  apply orb_prop in Hv as [Hv|Hv].
  - apply orb_prop in Hv as [Hv|Hv].
    +
      unfold in_hull in Hv. apply andb_prop in Hv as [Hv1 Hv2]. apply Z.leb_le in Hv1. apply Z.ltb_lt in Hv2. lia.
    +
      apply Z.leb_le in Hv. lia.
  - apply andb_prop in Hv as [_ Hv]. rewrite Hlz in Hv. cbn [negb orb] in Hv.

    pose proof (page_base_le w) as (P1 & P2 & P3).
    unfold page_allowedb, allowA. apply existsb_exists. unfold page_size.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    unfold in_allow in Hv. apply orb_prop in Hv as [Hv|Hv].
    + unfold in_vis in Hv. apply existsb_exists in Hv as [p [Hin Hb]]. apply andb_prop in Hb as [Hb1 Hb2].
      apply Z.leb_le in Hb1. apply Z.ltb_lt in Hb2.
      exists (pagedown (uE E (fst p)), pageup (uE E (fst p) + uE E (snd p))). split.
      * apply in_flat_map. exists p. split; [apply in_or_app; left; exact Hin|]. left. reflexivity.
      * cbn [fst snd]. apply andb_true_intro. split; apply Z.leb_le; unfold pagedown, pageup; lia.
    + unfold in_sh in Hv. apply existsb_exists in Hv as [p [Hin Hb]]. apply andb_prop in Hb as [Hb1 Hb2].
      apply Z.leb_le in Hb1. apply Z.ltb_lt in Hb2.
      exists (pagedown (sh_lo E p), pageup (sh_hi E p)). split.
      * apply in_flat_map. exists p. split; [apply in_or_app; left; exact Hin|]. right. left. reflexivity.
      * cbn [fst snd]. apply andb_true_intro. split; apply Z.leb_le; unfold pagedown, pageup; lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma H_off_segments_cs : forall E cs model, H_off_segments SEGS (hid E cs model).
Proof using HULL_ok SEGS_in_hull argH_high.
  intros E cs model a Hh. unfold hid in Hh. apply orb_prop in Hh as [Ha|Hv].
  - apply SEGS_in_hull. unfold in_hull. pose proof (argH_high _ _ Ha). pose proof HULL_ok as HU; unfold hull_ok in HU; destruct HU as (?&?&?&?).
    unfold CEIL, KHI in *. apply andb_false_iff. right. apply Z.ltb_ge. lia.
  - apply negb_true_iff in Hv. unfold vis in Hv. apply orb_false_iff in Hv as [Hv _]. apply orb_false_iff in Hv as [Hv _].
    apply SEGS_in_hull. exact Hv.
Qed.

Lemma mrestrict_munrestrict_clean : forall (H : word -> bool) FULL m',
  (forall a, H a = true -> m' a = None) ->
  mrestrict H (munrestrict H FULL m') = m'.
Proof using .
  intros H FULL m' Hc. apply functional_extensionality. intros a.
  unfold mrestrict, munrestrict. destruct (H a) eqn:Ha; [symmetry; apply Hc; exact Ha | reflexivity].
Qed.

Lemma vis_same : forall E cs model model',
  same_but_materialized model model' -> vis E cs model' = vis E cs model.
Proof using .
  intros E cs model model' Hs. pose proof (same_but_materialized_frame _ _ Hs) as Hfr.
  apply functional_extensionality. intros a. unfold vis.
  replace (m_vmmaps model') with (m_vmmaps model) by (symmetry; apply Hfr).
  replace (m_vm_lazy model') with (m_vm_lazy model) by (symmetry; apply Hfr). reflexivity.
Qed.

Lemma hid_same : forall E cs model model',
  same_but_materialized model model' -> hid E cs model' = hid E cs model.
Proof using . intros. unfold hid. apply functional_extensionality. intros a. rewrite (vis_same _ _ _ _ H). reflexivity. Qed.

Lemma vis_ext : forall E cs cs' model,
  a_vis cs' = a_vis cs -> vis E cs' model = vis E cs model.
Proof using . intros E cs cs' model Ha. apply functional_extensionality. intros a. unfold vis, in_allow, in_vis, in_sh. rewrite Ha. reflexivity. Qed.
Lemma hid_ext : forall E cs cs' model,
  a_vis cs' = a_vis cs -> hid E cs' model = hid E cs model.
Proof using . intros. unfold hid. apply functional_extensionality. intros a. rewrite (vis_ext _ _ _ _ H). reflexivity. Qed.

Lemma cs_ok_frame : forall E cs R FULL model ss' R' FULL' model',
  cs_ok E cs R FULL model ->
  same_but_materialized model model' ->
  MInv (allowA E cs) model' ->
  regs_ok E (s_regs ss') R' -> s_log ss' = [] ->
  know_ok SEGS E (Mr E cs model FULL') (s_know ss') ->
  (forall a, hid E cs model a = true -> FULL' a = FULL a) ->
  cs_ok E (with_ss cs ss') R' FULL' model'.
Proof using SINV_frame.
  intros E cs R FULL model ss' R' FULL' model' HC Hs Hinv HR HL HK Hhid.
  pose proof (same_but_materialized_frame _ _ Hs) as Hfr.
  assert (Evm : m_vmmaps model' = m_vmmaps model) by apply Hfr.
  assert (Elz : m_vm_lazy model' = m_vm_lazy model) by apply Hfr.
  assert (Ekn : m_kernel model' = m_kernel model) by (rewrite Hs; reflexivity).
  assert (Erd : m_channel_reader model' = m_channel_reader model) by (rewrite Hs; reflexivity).
  destruct HC. constructor; cbn [with_ss a_ss a_maps a_totsz a_ylo a_eager a_vis a_abytes a_brk a_fd a_tidset kn];
    rewrite ?Evm, ?Elz, ?Ekn, ?Erd; try assumption.
  - unfold Mr. rewrite (hid_same _ _ _ _ Hs). exact HK.
  - replace (m_halted model') with (m_halted model) by (symmetry; apply Hfr). assumption.
  - unfold fds_ok in *. replace (m_fds model') with (m_fds model) by (symmetry; apply Hfr).
    replace (m_fs model') with (m_fs model) by (symmetry; apply Hfr). assumption.
  - replace (m_fs model') with (m_fs model) by (symmetry; apply Hfr). assumption.
  - intros Ht. replace (m_tid model') with (m_tid model) by (symmetry; apply Hfr). auto.
  - unfold model_ivs_wf in *. rewrite Evm, Elz. assumption.
  - replace (eager_used model') with (eager_used model) by (symmetry; apply Hfr). assumption.
  - intros a Hh. rewrite (hid_same _ _ _ _ Hs) in Hh. rewrite (Hhid a Hh). auto.
  - eapply SINV_frame; [|eassumption]. intros a Ha. apply Hhid. unfold hid. rewrite Ha. reflexivity.
  - unfold lazy_in_maps in *. rewrite Evm, Elz. assumption.
Qed.

Lemma know_ok_filter : forall E M f k, know_ok SEGS E M k -> know_ok SEGS E M (List.filter f k).
Proof using .
  intros E M f k HK. unfold know_ok in *. apply Forall_forall. intros K Hin.
  apply filter_In in Hin as [Hin _]. exact (proj1 (Forall_forall _ _) HK K Hin).
Qed.

Lemma cs_ok_set_kn : forall E cs R FULL model k',
  cs_ok E cs R FULL model -> know_ok SEGS E (Mr E cs model FULL) k' ->
  cs_ok E (set_kn cs k') R FULL model.
Proof using .
  intros E cs R FULL model k' HC HK.
  destruct HC; constructor; cbn [set_kn with_ss a_ss a_maps a_totsz a_ylo a_eager a_vis a_abytes a_brk a_fd a_tidset kn mk_ss s_regs s_log s_know];
    try assumption; reflexivity.
Qed.

Lemma cs_gc_ok : forall gb E cs R FULL model, cs_ok E cs R FULL model -> cs_ok E (cs_gc gb cs) R FULL model.
Proof using .
  intros gb E cs R FULL model HC. unfold cs_gc. destruct (split_lit (reg cs 2)) as [spb spk].
  apply cs_ok_set_kn; [exact HC|]. apply know_ok_filter. exact (co_know _ _ _ _ _ HC).
Qed.

Lemma mk_itab_ranges_acc_sound : forall rs t, itab_sound SEGS t -> itab_sound SEGS (mk_itab_ranges_acc SEGS rs t).
Proof using .
  induction rs as [|[lo n] rs IH]; intros t Ht; cbn [mk_itab_ranges_acc]; [exact Ht|].
  apply IH. apply mk_itab_fuel_sound. exact Ht.
Qed.
Lemma mk_itab_ranges_sound : forall rs, itab_sound SEGS (mk_itab_ranges SEGS rs).
Proof using .
  intros rs. unfold mk_itab_ranges. apply mk_itab_ranges_acc_sound.
  intros pc i. unfold itab_lookup. destruct pc; try discriminate. rewrite pt_get_leaf. discriminate.
Qed.

Lemma pc_set_kn : forall cs k, pc (set_kn cs k) = pc cs.
Proof using . reflexivity. Qed.
Lemma pc_cs_gc : forall gb cs, pc (cs_gc gb cs) = pc cs.
Proof using . intros gb cs. unfold cs_gc. destruct (split_lit (reg cs 2)); reflexivity. Qed.

Lemma drop_ixs_incl : forall ixs i k K, In K (drop_ixs ixs i k) -> In K k.
Proof using .
  intros ixs i k. revert i. induction k as [|K' r IH]; intros i K Hin; cbn [drop_ixs] in Hin.
  - exact Hin.
  - destruct (existsb (Nat.eqb i) ixs).
    + right. eapply IH. exact Hin.
    + destruct Hin as [<-|Hin]; [left; reflexivity | right; eapply IH; exact Hin].
Qed.

Lemma forget_sound : forall E cs R FULL model ixs,
  cs_ok E cs R FULL model -> cs_ok E (set_kn cs (drop_ixs ixs 0 (kn cs))) R FULL model.
Proof using .
  intros E cs R FULL model ixs HC. apply cs_ok_set_kn; [exact HC|].
  unfold know_ok. apply Forall_forall. intros K Hin. apply drop_ixs_incl in Hin.
  exact (proj1 (Forall_forall _ _) (co_know _ _ _ _ _ HC) K Hin).
Qed.

Definition kfoot (E : env) (K : kentry) : option (Z * Z) :=
  match K with
  | KWord a w _ => Some (estart E a, Z.of_nat w)
  | KZero a l => Some (estart E a, elenZ E l)
  | KBlob a l _ => Some (estart E a, elenZ E l)
  | KImg lo hi => Some (lo, hi - lo)%Z
  | KWr a n => Some (estart E a, elenZ E n)
  | KFill a l _ => Some (estart E a, elenZ E l)
  | KUnk a l => Some (estart E a, elenZ E l)
  | KAlign _ _ | KRange _ _ _ | KDisj _ _ _ _ => None
  end.

Definition kfoot_apart (E : env) (K : kentry) (lo n : Z) : Prop :=
  match kfoot E K with
  | None => True
  | Some (s, l) => (s + l <= lo \/ lo + n <= s)%Z
  end.

Lemma kentry_keep_sem : forall E M M' K lo n,
  kentry_ok SEGS E M K -> kfoot_apart E K lo n ->
  (forall x : word, (bv_unsigned x < lo \/ lo + n <= bv_unsigned x)%Z -> M' x = M x) ->
  kentry_ok SEGS E M' K.
Proof using .
  intros E M M' K lo n HK Hap Hout.
  assert (RD : forall (a : word) k, (bv_unsigned a + Z.of_nat k <= 2 ^ 64)%Z ->
     (bv_unsigned a + Z.of_nat k <= lo \/ lo + n <= bv_unsigned a)%Z ->
     rdn SEGS M' a k = rdn SEGS M a k).
  { intros a k Hnw Hd. apply rdn_ext; [exact Hnw|]. intros x Hx. apply Hout. lia. }
  unfold kfoot_apart, kfoot in Hap.
  destruct K as [[b k] w v|[b k] nn|[b k] nn kb|ilo ihi|e m|e rlo rhi|[b k] nn|a1 n1 a2 n2|[b k] nn fc|[b k] nn]; cbn [kentry_ok] in *;
    try exact HK.
  7: {   destruct HK as [Hfl Hz]. split; [exact Hfl|]. intros i Hi.
    destruct Hfl as (F1 & F2 & F3 & F4).
    rewrite Hout; [apply Hz; exact Hi|]. rewrite u64_lit by lia. lia. }
  6: {   destruct HK as [Hfl Hz]. split; [exact Hfl|]. intros i Hi.
    destruct Hfl as (F1 & F2 & F3 & F4).
    rewrite Hout; [apply Hz; exact Hi|]. rewrite u64_lit by lia. lia. }
  -   destruct HK as (Hw & Hfl & Hrd). split; [exact Hw|]. split; [exact Hfl|].
    rewrite RD; [exact Hrd | rewrite (flat_u E _ _ Hfl); destruct Hfl; lia | rewrite (flat_u E _ _ Hfl); lia].
  -   destruct HK as [Hfl Hz]. split; [exact Hfl|]. intros i Hi.
    destruct Hfl as (F1 & F2 & F3 & F4).
    rewrite Hout; [apply Hz; exact Hi|]. rewrite u64_lit by lia. lia.
  -   destruct HK as (Hfl & Hlen & Hz). split; [exact Hfl|]. split; [exact Hlen|]. intros i Hi.
    destruct Hfl as (F1 & F2 & F3 & F4).
    rewrite Hout; [apply Hz; exact Hi|]. rewrite u64_lit by lia. lia.
  -   destruct HK as (HA & HB & HC). split; [exact HA|]. split; [exact HB|]. intros i Hi.
    rewrite Hout; [apply HC; lia|]. rewrite u64_lit by lia. lia.
  -   destruct HK as [Hfl Hs]. split; [exact Hfl|]. intros d m Hd0 Hdm.
    pose proof (Hs d m Hd0 Hdm) as H. destruct Hfl as (F1 & F2 & F3 & F4).
    destruct m as [|m']; [reflexivity|].
    apply store_ok_of_all; [rewrite u64_lit by lia; lia|].
    intros x Hx. rewrite u64_lit in Hx by lia.
    unfold wview. rewrite Hout by lia. fold (wview SEGS M x).
    eapply (store_ok_all SEGS M (Datatypes.S m')); [| exact H |]; rewrite u64_lit by lia; lia.
Qed.

Lemma elenZ_lit : forall E z, (0 <= z < 2 ^ 64)%Z -> elenZ E (ELit z) = z.
Proof using . intros E z Hz. unfold elenZ. cbn [edenot]. rewrite u64_lit by lia. reflexivity. Qed.

Lemma kentry_apart_b_sem : forall E M allkn K ub uk un,
  know_ok SEGS E M allkn -> kentry_apart_b allkn ub uk un K = true ->
  kfoot_apart E K (estart E (SA ub uk)) (elenZ E un).
Proof using .
  intros E M allkn K ub uk un Hall Hb. unfold kfoot_apart, kfoot.
  destruct K as [[b k] w v|[b k] nn|[b k] nn kb|ilo ihi|e m|e rlo rhi|[b k] nn|a1 n1 a2 n2|[b k] nn fc|[b k] nn]; cbn [kentry_apart_b] in Hb;
    try exact I; try discriminate.
  7: { pose proof (ranges_apart_x_sound SEGS E M allkn _ _ _ _ _ _ Hall Hb). lia. }
  6: { pose proof (ranges_apart_x_sound SEGS E M allkn _ _ _ _ _ _ Hall Hb). lia. }
  - apply andb_prop in Hb as [Hw Hb]. apply Nat.leb_le in Hw.
    pose proof (ranges_apart_x_sound SEGS E M allkn _ _ _ _ _ _ Hall Hb) as Hd.
    rewrite (elenZ_lit E (Z.of_nat w)) in Hd by lia. lia.
  - pose proof (ranges_apart_x_sound SEGS E M allkn _ _ _ _ _ _ Hall Hb). lia.
  - pose proof (ranges_apart_x_sound SEGS E M allkn _ _ _ _ _ _ Hall Hb). lia.
  - apply andb_prop in Hb as [Hb Hap]. apply andb_prop in Hb as [Hb Hlt]. apply andb_prop in Hb as [H0 Hl].
    apply Z.leb_le in H0. apply Z.leb_le in Hl. apply Z.ltb_lt in Hlt. unfold two64 in Hlt.
    pose proof (ranges_apart_x_sound SEGS E M allkn _ _ _ _ _ _ Hall Hap) as Hd.
    rewrite (elenZ_lit E (ihi - ilo)) in Hd by lia.
    unfold estart in Hd at 2 3. cbn [a_base a_off edenot] in Hd.
    rewrite !u64_lit in Hd by lia. lia.
  - pose proof (ranges_apart_x_sound SEGS E M allkn _ _ _ _ _ _ Hall Hb). lia.
Qed.

Lemma kentry_apart_keep : forall E M M' allkn K (ub : expr) uk un,
  know_ok SEGS E M allkn -> kentry_ok SEGS E M K ->
  kentry_apart_b allkn ub uk un K = true ->
  (forall x : word, (bv_unsigned x < estart E (SA ub uk) \/ estart E (SA ub uk) + elenZ E un <= bv_unsigned x)%Z ->
                     M' x = M x) ->
  kentry_ok SEGS E M' K.
Proof using .
  intros E M M' allkn K ub uk un Hall HK Hb Hout.
  eapply kentry_keep_sem; [exact HK | eapply kentry_apart_b_sem; [exact Hall | exact Hb] | exact Hout].
Qed.

Lemma kentry_apart_bp_eq : forall allkn ub uk un K,
  kentry_apart_bp allkn (mk_sprep allkn ub uk un) ub uk un K = kentry_apart_b allkn ub uk un K.
Proof using .
  intros allkn ub uk un K. destruct K as [[kb kk] w' v|[kb kk] len|[kb kk] len bk|lo hi|e' m'|e' lo' hi'|[eb ek] en|c1 m1 c2 m2|[kb kk] len fc|[kb kk] len];
    cbn [kentry_apart_bp kentry_apart_b]; rewrite ?ranges_apart_p_eq; reflexivity.
Qed.

Lemma havoc1p_eq : forall k ub uk un K,
  havoc1p k (mk_sprep k ub uk un) ub uk un K = havoc1 k ub uk un K.
Proof using . intros. unfold havoc1p, havoc1. rewrite kentry_apart_bp_eq. reflexivity. Qed.

Lemma know_ok_havoc : forall E M M' k b o n,
  know_ok SEGS E M k ->
  (forall x : word, (bv_unsigned x < estart E (SA b o) \/ estart E (SA b o) + elenZ E n <= bv_unsigned x)%Z -> M' x = M x) ->
  mem_grows M M' ->
  know_ok SEGS E M' (kn_havoc k b o n).
Proof using .
  intros E M M' k b o n HK Hout Hg. unfold kn_havoc, know_ok. cbv zeta.
  apply Forall_flat_map. apply Forall_forall. intros K Hin.
  pose proof (proj1 (Forall_forall _ _) HK _ Hin) as HKK.
  rewrite havoc1p_eq. unfold havoc1.
  destruct (kwr_b K || kentry_apart_b k b o n K)%bool eqn:Hf.
  - apply Forall_one. apply orb_prop in Hf as [Hw|Ha].
    + destruct K as [| | | | | |[wb wk] wn| | |]; try discriminate.
      destruct HKK as [Hfl Hs]. cbn [kentry_ok]. split; [exact Hfl|].
      intros d m Hd Hdm. eapply store_ok_mono; [exact Hg | apply Hs; assumption].
    + eapply kentry_apart_keep; eassumption.
  - destruct K as [|[kb kk] len| | | | | | |[kb kk] len fc|[kb kk] len]; try constructor.
    + eapply kzero_cut_sound; [exact HK | exact HKK | exact Hout].
    + eapply kfill_cut_sound; [exact HK | exact HKK | exact Hout].
    + eapply kunk_cut_sound; [exact HK | exact HKK | exact Hout].
Qed.

Definition pw_kind (mk : saddr -> expr -> kentry) (P : (word -> option byte) -> word -> Prop) : Prop :=
  forall E M a n,
    kentry_ok SEGS E M (mk a n)
    <-> (flat E a (elenZ E n) /\ forall i, (0 <= i < elenZ E n)%Z -> P M (Z_to_bv 64 (estart E a + i))).

Lemma pw_kind_wr : pw_kind KWr (fun M x => wview SEGS M x <> None).
Proof using .
  intros E M a n. cbn [kentry_ok]. split; intros [Hfl H]; split; try exact Hfl.
  - intros i Hi. pose proof (H i 1%nat ltac:(lia) ltac:(cbn; lia)) as S1. cbn [store_ok] in S1.
    destruct (wview SEGS M (Z_to_bv 64 (estart E a + i))); [discriminate | discriminate].
  - intros d m Hd Hdm. pose proof Hfl as Hfl0. destruct Hfl as (F1 & F2 & F3 & F4).
    destruct m as [|m']; [reflexivity|]. set (m := Datatypes.S m') in *.
    assert (Hm : 1 <= Z.of_nat m) by (subst m; rewrite Nat2Z.inj_succ; lia).
    assert (Hu : bv_unsigned (Z_to_bv 64 (estart E a + d)) = estart E a + d) by (apply u_small; lia).
    apply store_ok_of_all; rewrite Hu; [lia|].
    intros x Hx. replace x with (Z_to_bv 64 (estart E a + (bv_unsigned x - estart E a))).
    + apply H. lia.
    + apply bv_eq. rewrite u_small; [lia|]. pose proof (u64_range x). lia.
Qed.

Lemma kcut_pw_sound : forall mk P E M0 M M' allkn wb wk wn kb kk len,
  pw_kind mk P ->
  know_ok SEGS E M0 allkn ->
  kentry_ok SEGS E M (mk (SA kb kk) len) ->
  (forall x : word,
     (bv_unsigned x < estart E (SA wb wk) \/ estart E (SA wb wk) + elenZ E wn <= bv_unsigned x)%Z ->
     P M x -> P M' x) ->
  Forall (kentry_ok SEGS E M') (kcut mk allkn wb wk wn kb kk len).
Proof using .
  intros mk P E M0 M M' allkn wb wk wn kb kk len Hkind Hall HK Hout.
  apply (proj1 (Hkind E M _ _)) in HK. destruct HK as [Hfl Hz].
  unfold kcut.
  set (ws := mkAlu ALU_ADD wb (ELit wk)). set (ks := mkAlu ALU_ADD kb (ELit kk)).
  assert (Uws : eqm (bv_unsigned (edenot E ws)) (estart E (SA wb wk))).
  { subst ws. rewrite mkAlu_denot. unfold estart; cbn [a_base a_off edenot].
    eapply eqm_trans; [apply u_add_eqm|]. apply eqm_add; [apply eqm_refl|apply eqm_u_lit]. }
  assert (Uks : eqm (bv_unsigned (edenot E ks)) (estart E (SA kb kk))).
  { subst ks. rewrite mkAlu_denot. unfold estart; cbn [a_base a_off edenot].
    eapply eqm_trans; [apply u_add_eqm|]. apply eqm_add; [apply eqm_refl|apply eqm_u_lit]. }
  pose proof Hfl as Hfl0. destruct Hfl as (F1 & F2 & F3 & F4).
  apply Forall_app; split.
  -
    destruct (lin_ge0 allkn [(kb, kk)] [(wb, wk)]); [constructor|].
    destruct (lin_ge0 allkn [(wb, wk)] [(kb, kk)]) eqn:H1; [|constructor].
    destruct (lin_ge0 allkn [(kb, kk); (len, 0%Z)] [(wb, wk)]) eqn:H2; [|constructor].
    pose proof (lin_ge0_sound SEGS E M0 allkn _ _ Hall H1) as A0. cbn [xt_den] in A0.
    pose proof (lin_ge0_sound SEGS E M0 allkn _ _ Hall H2) as B0. cbn [xt_den] in B0.
    constructor; [|constructor]. apply (proj2 (Hkind E M' _ _)).
    assert (HL : elenZ E (mkAlu ALU_SUB ws ks) = (estart E (SA wb wk) - estart E (SA kb kk))%Z).
    { unfold elenZ. rewrite mkAlu_denot.
      assert (eqm (bv_unsigned (alu64 ALU_SUB (edenot E ws) (edenot E ks))) (estart E (SA wb wk) - estart E (SA kb kk))) as [q Hq].
      { eapply eqm_trans; [apply u_sub_eqm|]. apply eqm_add; [exact Uws|]. destruct Uks as [q Hq]. exists (-q)%Z. lia. }
      pose proof (u64_range (alu64 ALU_SUB (edenot E ws) (edenot E ks))) as R.
      pose proof (u64_range (edenot E len)) as RL.
      unfold flat, estart, elenZ in *; cbn [a_base a_off] in *. lia. }
    rewrite HL. split.
    + unfold flat in *. unfold estart, elenZ in *; cbn [a_base a_off] in *. lia.
    + intros i Hi. apply Hout; [|apply Hz]; unfold estart, elenZ in *; cbn [a_base a_off] in *; [|lia].
      left. rewrite u_small; lia.
  -
    destruct (lin_ge0 allkn [(kb, kk); (len, 0%Z)] [(wb, wk); (wn, 0%Z)]) eqn:H1; [|constructor].
    destruct (lin_ge0 allkn [(wb, wk); (wn, 0%Z)] [(kb, kk)]) eqn:H2; [|constructor].
    destruct (lin_ge0 allkn [(ELit 0, (two64 - 1)%Z)] [(kb, kk); (len, 0%Z)]) eqn:H3; [|constructor].
    pose proof (lin_ge0_sound SEGS E M0 allkn _ _ Hall H1) as A0. cbn [xt_den] in A0.
    pose proof (lin_ge0_sound SEGS E M0 allkn _ _ Hall H2) as B0. cbn [xt_den] in B0.
    pose proof (lin_ge0_sound SEGS E M0 allkn _ _ Hall H3) as C0. cbn [xt_den edenot] in C0.
    rewrite u_lit0 in C0. unfold two64 in C0.
    cbv zeta.
    set (we := mkAlu ALU_ADD ws wn).
    assert (Uwe : eqm (bv_unsigned (edenot E we)) (estart E (SA wb wk) + elenZ E wn)).
    { subst we. rewrite mkAlu_denot. eapply eqm_trans; [apply u_add_eqm|]. apply eqm_add; [exact Uws|apply eqm_refl]. }
    destruct (split_lit we) as [hb ho] eqn:Hsp.
    lazymatch goal with |- Forall _ [mk ?ha0 _] => set (ha := ha0) end.
    assert (Hst : estart E ha = (estart E (SA wb wk) + elenZ E wn)%Z).
    { subst ha.
      destruct (lin_ge0 allkn [(hb, ho)] [(wb, wk); (wn, 0%Z)] && lin_ge0 allkn [(wb, wk); (wn, 0%Z)] [(hb, ho)])%bool eqn:Hh.
      - apply andb_prop in Hh as [Hh1 Hh2].
        pose proof (lin_ge0_sound SEGS E M0 allkn _ _ Hall Hh1) as C1. cbn [xt_den] in C1.
        pose proof (lin_ge0_sound SEGS E M0 allkn _ _ Hall Hh2) as C2. cbn [xt_den] in C2.
        unfold estart, elenZ in *; cbn [a_base a_off] in *. lia.
      - unfold estart at 1; cbn [a_base a_off]. rewrite Z.add_0_r.
        destruct Uwe as [q Hq]. pose proof (u64_range (edenot E we)).
        pose proof (u64_range (edenot E len)) as RL.
        unfold flat, estart, elenZ in *; cbn [a_base a_off] in *. lia. }
    assert (HL : elenZ E (mkAlu ALU_SUB (mkAlu ALU_ADD ks len) we)
                 = (estart E (SA kb kk) + elenZ E len - (estart E (SA wb wk) + elenZ E wn))%Z).
    { unfold elenZ at 1. rewrite mkAlu_denot.
      assert (eqm (bv_unsigned (alu64 ALU_SUB (edenot E (mkAlu ALU_ADD ks len)) (edenot E we)))
                  (estart E (SA kb kk) + elenZ E len - (estart E (SA wb wk) + elenZ E wn))) as [q Hq].
      { eapply eqm_trans; [apply u_sub_eqm|]. apply eqm_add.
        - rewrite mkAlu_denot. eapply eqm_trans; [apply u_add_eqm|]. apply eqm_add; [exact Uks|apply eqm_refl].
        - destruct Uwe as [q Hq]. exists (-q)%Z. lia. }
      pose proof (u64_range (alu64 ALU_SUB (edenot E (mkAlu ALU_ADD ks len)) (edenot E we))) as R.
      pose proof (u64_range (edenot E len)) as RL.
      unfold flat, estart, elenZ in *; cbn [a_base a_off] in *. lia. }
    constructor; [|constructor]. apply (proj2 (Hkind E M' _ _)). rewrite HL.
    split.
    + unfold flat. rewrite Hst. pose proof (u64_range (edenot E len)) as RL.
      unfold flat, estart, elenZ in *; cbn [a_base a_off] in *. lia.
    + intros i Hi. rewrite Hst.
      apply Hout.
      * right. pose proof (u64_range (edenot E len)) as RL.
        rewrite u_small; unfold flat, estart, elenZ in *; cbn [a_base a_off] in *; lia.
      * replace (estart E (SA wb wk) + elenZ E wn + i)%Z
          with (estart E (SA kb kk) + (estart E (SA wb wk) + elenZ E wn - estart E (SA kb kk) + i))%Z by lia.
        apply Hz. unfold estart, elenZ in *; cbn [a_base a_off] in *. lia.
Qed.

Lemma kwr_cut_sound : forall E M0 M M' allkn wb wk wn kb kk len,
  know_ok SEGS E M0 allkn ->
  kentry_ok SEGS E M (KWr (SA kb kk) len) ->
  (forall x : word,
     (bv_unsigned x < estart E (SA wb wk) \/ estart E (SA wb wk) + elenZ E wn <= bv_unsigned x)%Z ->
     M' x = M x) ->
  Forall (kentry_ok SEGS E M') (kwr_cut allkn wb wk wn kb kk len).
Proof using .
  intros. eapply (kcut_pw_sound KWr _ E M0 M M'); [apply pw_kind_wr | eassumption | eassumption |].
  intros x Hx HP. unfold wview in *. rewrite (H1 x Hx). exact HP.
Qed.

Lemma cutout1p_eq : forall k ub uk un K,
  cutout1p k (mk_sprep k ub uk un) ub uk un K = cutout1 k ub uk un K.
Proof using . intros. unfold cutout1p, cutout1. rewrite kentry_apart_bp_eq. reflexivity. Qed.

Lemma know_ok_cutout : forall E M M' k b o n,
  know_ok SEGS E M k ->
  (forall x : word, (bv_unsigned x < estart E (SA b o) \/ estart E (SA b o) + elenZ E n <= bv_unsigned x)%Z -> M' x = M x) ->
  know_ok SEGS E M' (kn_cutout k b o n).
Proof using .
  intros E M M' k b o n HK Hout. unfold kn_cutout, know_ok. cbv zeta.
  apply Forall_flat_map. apply Forall_forall. intros K Hin.
  pose proof (proj1 (Forall_forall _ _) HK _ Hin) as HKK.
  rewrite cutout1p_eq. unfold cutout1.
  destruct (kentry_apart_b k b o n K) eqn:Hf.
  - apply Forall_one. eapply kentry_apart_keep; eassumption.
  - destruct K as [|[kb kk] len| | | | |[kb kk] len| |[kb kk] len fc|[kb kk] len]; try constructor.
    + eapply kzero_cut_sound; [exact HK | exact HKK | exact Hout].
    + eapply kwr_cut_sound; [exact HK | exact HKK | exact Hout].
    + eapply kfill_cut_sound; [exact HK | exact HKK | exact Hout].
    + eapply kunk_cut_sound; [exact HK | exact HKK | exact Hout].
Qed.

Lemma droprange_sound : forall E cs R FULL model b n,
  cs_ok E cs R FULL model -> cs_ok E (node_droprange cs b n) R FULL model.
Proof using .
  intros E cs R FULL model b n HC. unfold node_droprange. rewrite kn_havocM_eq. destruct (split_lit b) as [bb bk].
  apply cs_ok_set_kn; [exact HC|]. eapply know_ok_havoc; [exact (co_know _ _ _ _ _ HC) | intros; reflexivity | apply mem_grows_refl].
Qed.

Lemma bump_sound : forall E cs R FULL model m cs',
  cs_ok E cs R FULL model -> node_bump cs m = Some cs' -> cs_ok E cs' R FULL model /\ pc cs' = pc cs.
Proof using .
  intros E cs R FULL model m cs' HC H. unfold node_bump in H. destruct (Nat.leb (nxt cs) m); [|discriminate]. injection H as <-.
  split; [|reflexivity].
  destruct HC; constructor; cbn [bump with_ss a_ss mk_ss s_regs s_log s_know kn a_maps a_totsz a_ylo a_eager a_vis a_abytes a_brk a_fd a_tidset];
    try assumption; reflexivity.
Qed.

Lemma mkind_eqb_eq : forall a b, mkind_eqb a b = true -> a = b.
Proof using . intros [] []; cbn; intros; first [reflexivity | discriminate]. Qed.
Lemma kentry_eqb_eq : forall x y, kentry_eqb x y = true -> x = y.
Proof using .
  intros x y H. destruct x, y; cbn [kentry_eqb] in H; try discriminate;
  repeat match goal with
    | H : (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H
    end;
  repeat match goal with
    | H : saddr_eqb _ _ = true |- _ => apply saddr_eqb_eq in H
    | H : expr_eqb _ _ = true |- _ => apply expr_eqb_eq in H
    | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
    | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
    end; subst; reflexivity.
Qed.
Lemma amap_eqb_eq : forall x y, amap_eqb x y = true -> x = y.
Proof using .
  intros [b l k] [b' l' k'] H. unfold amap_eqb in H. cbn [am_base am_len am_kind] in H.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply expr_eqb_eq in H1. apply expr_eqb_eq in H2. apply mkind_eqb_eq in H3. congruence.
Qed.
Lemma pair_eqb_eq : forall x y, pair_eqb x y = true -> x = y.
Proof using .
  intros [a b] [a' b'] H. unfold pair_eqb in H. cbn [fst snd] in H. apply andb_prop in H as [H1 H2].
  apply expr_eqb_eq in H1. apply expr_eqb_eq in H2. congruence.
Qed.
Lemma afd_eqb_eq : forall x y, afd_eqb x y = true -> x = y.
Proof using .
  intros [|k l o|] [|k' l' o'|] H; cbn [afd_eqb] in H; try discriminate; try reflexivity.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.eqb_eq in H1. apply expr_eqb_eq in H2. apply expr_eqb_eq in H3. congruence.
Qed.
Lemma list_eqb_eq : forall {T} (eqb : T -> T -> bool), (forall x y, eqb x y = true -> x = y) ->
  forall x y, list_eqb eqb x y = true -> x = y.
Proof using .
  intros T eqb Heq x. induction x as [|a x IH]; intros [|b y] H; cbn [list_eqb] in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. rewrite (Heq _ _ H1), (IH _ H2). reflexivity.
Qed.

Definition kimg_in_hull (k : list kentry) : Prop :=
  Forall (fun K => match K with KImg lo hi => img_lo A <= lo /\ hi <= img_hi A | _ => True end) k.

Lemma kimg_clip_in_hull : forall k, kimg_in_hull (kimg_clip A k).
Proof using .
  intros k. unfold kimg_in_hull, kimg_clip. apply Forall_forall. intros K Hin. apply filter_In in Hin as [_ Hb].
  destruct K; try exact I. apply andb_prop in Hb as [Hb H3]. apply andb_prop in Hb as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H3. lia.
Qed.

Lemma kimg_clip_incl : forall k K, In K (kimg_clip A k) -> In K k.
Proof using . intros k K H. unfold kimg_clip in H. apply filter_In in H as [H _]. exact H. Qed.

Lemma kimg_in_hull_app : forall k1 k2, kimg_in_hull k1 -> kimg_in_hull k2 -> kimg_in_hull (k1 ++ k2).
Proof using . intros. unfold kimg_in_hull in *. apply Forall_app. auto. Qed.

Lemma hid_hull : forall E cs model (a : word), in_hull A (bv_unsigned a) = true -> hid E cs model a = false.
Proof using HULL_ok argH_high.
  intros E cs model a Hh. unfold hid, vis. rewrite Hh. cbn [orb].
  destruct (argH E a) eqn:Ha; [|reflexivity]. exfalso.
  pose proof (argH_high _ _ Ha). unfold in_hull in Hh. apply andb_prop in Hh as [_ Hh]. apply Z.ltb_lt in Hh.
  pose proof HULL_ok as HU; unfold hull_ok in HU; destruct HU as (?&?&?&?). unfold CEIL, KHI in *. lia.
Qed.

Lemma rdn_visible : forall (H : word -> bool) FULL (a : word) w bs,
  H_off_segments SEGS H ->
  rdn SEGS (mrestrict H FULL) a w = Some bs ->
  forall x : word, bv_unsigned a <= bv_unsigned x < bv_unsigned a + Z.of_nat w -> H x = false.
Proof using .
  intros H FULL a w. revert a. induction w as [|w IH]; intros a bs HH Hr x Hx; [lia|].
  cbn [rdn] in Hr. unfold mrestrict in Hr at 1.
  destruct (H a) eqn:Ha.
  -
    assert (Hs : seg_rom SEGS a = None).
    { unfold seg_rom. rewrite (memory_read1_hidden SEGS H HH a Ha). reflexivity. }
    rewrite Hs in Hr. discriminate.
  - destruct (Z.eq_dec (bv_unsigned x) (bv_unsigned a)) as [Heq|Hne].
    + assert (x = a) by (apply bv_eq; exact Heq). subst x. exact Ha.
    + fold (mrestrict H FULL) in Hr.
      destruct (match FULL a with Some b => Some b | None => seg_rom SEGS a end) as [b|]; [|discriminate].
      destruct (rdn SEGS (mrestrict H FULL) (a + 1)%bv w) as [rest|] eqn:Hr2; [|discriminate].
      pose proof (u64_range x).
      assert (Hu1 : bv_unsigned (a + 1)%bv = bv_unsigned a + 1) by (apply u_add1; lia).
      eapply (IH (a + 1)%bv rest HH Hr2). rewrite Hu1. lia.
Qed.

Lemma know_ok_unhide : forall E (H1 H2 : word -> bool) FULL k,
  H_off_segments SEGS H1 ->
  kimg_in_hull k ->
  (forall a, H2 a = true -> H1 a = true) ->
  (forall a : word, in_hull A (bv_unsigned a) = true -> H1 a = false) ->
  know_ok SEGS E (mrestrict H1 FULL) k -> know_ok SEGS E (mrestrict H2 FULL) k.
Proof using .
  intros E H1 H2 FULL k HH1 Hki Hsub Hhull HK.
  assert (AG : forall a, H1 a = false -> mrestrict H2 FULL a = mrestrict H1 FULL a).
  { intros a Ha. unfold mrestrict. rewrite Ha. destruct (H2 a) eqn:Ha2; [|reflexivity].
    rewrite (Hsub a Ha2) in Ha. discriminate. }
  assert (GR : mem_grows (mrestrict H1 FULL) (mrestrict H2 FULL)).
  { intros x Hx. unfold mrestrict in *. destruct (H1 x) eqn:H1x; [exfalso; apply Hx; reflexivity|].
    destruct (H2 x) eqn:H2x; [rewrite (Hsub x H2x) in H1x; discriminate | exact Hx]. }
  unfold know_ok in *. apply Forall_forall. intros K Hin.
  pose proof (proj1 (Forall_forall _ _) HK K Hin) as HKK.
  pose proof (proj1 (Forall_forall _ _) Hki K Hin) as HKi.
  destruct K as [a w v|a n|a n kb|lo hi|e m|e lo hi|a n|a1 n1 a2 n2|a n fc|a n]; cbn [kentry_ok] in *; try exact HKK.
  7: {   destruct HKK as [Hfl Hz]. split; [exact Hfl|]. intros i Hi.
    pose proof (Hz i Hi) as Hzi. rewrite AG; [exact Hzi|].
    unfold mrestrict in Hzi |- *. destruct (H1 _); [exfalso; apply Hzi; reflexivity | reflexivity]. }
  -   destruct HKK as (Hw & Hfl & Hrd). split; [exact Hw|]. split; [exact Hfl|].
    rewrite <- Hrd. apply rdn_ext.
    + rewrite (flat_u E _ _ Hfl). destruct Hfl as (?&?&?&?). lia.
    + intros x Hx. apply AG. eapply rdn_visible; [exact HH1 | exact Hrd | exact Hx].
  -   destruct HKK as [Hfl Hz]. split; [exact Hfl|]. intros i Hi.
    pose proof (Hz i Hi) as Hzi. rewrite AG; [exact Hzi|].
    unfold mrestrict in Hzi. destruct (H1 _); [discriminate | reflexivity].
  -   destruct HKK as (Hfl & Hlen & Hz). split; [exact Hfl|]. split; [exact Hlen|]. intros i Hi.
    pose proof (Hz i Hi) as Hzi. rewrite AG; [exact Hzi|].
    unfold mrestrict in Hzi. destruct (H1 _); [discriminate | reflexivity].
  -   destruct HKK as (HA & HB & HC). split; [exact HA|]. split; [exact HB|]. intros i Hi.
    assert (Hh : in_hull A (bv_unsigned (Z_to_bv 64 i)) = true).
    { unfold in_hull. rewrite u64_lit by lia. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
    rewrite AG; [apply HC; exact Hi | apply Hhull; exact Hh].
  -   destruct HKK as [Hfl Hs]. split; [exact Hfl|]. intros d m Hd Hdm.
    eapply store_ok_mono; [exact GR | apply Hs; assumption].
  -   destruct HKK as [Hfl Hz]. split; [exact Hfl|]. intros i Hi.
    pose proof (Hz i Hi) as Hzi. rewrite AG; [exact Hzi|].
    unfold mrestrict in Hzi. destruct (H1 _); [discriminate | reflexivity].
Qed.

Lemma vis_mono : forall E cs cs' model a,
  (forall z, in_allow E cs z = true -> in_allow E cs' z = true) ->
  vis E cs model a = true -> vis E cs' model a = true.
Proof using .
  intros E cs cs' model a Hm H. unfold vis in *.
  apply orb_true_iff in H. apply orb_true_iff. destruct H as [H|H]; [left; exact H|]. right.
  apply andb_true_iff in H as [H1 H2]. apply andb_true_iff. split; [exact H1|].
  apply orb_true_iff in H2. apply orb_true_iff. destruct H2 as [H2|H2]; [left; exact H2|]. right. apply Hm. exact H2.
Qed.

Lemma in_allow_cons : forall E cs p ss tot ylo eg gh ab brk fd tid z,
  in_allow E cs z = true -> in_allow E (ACS ss (a_maps cs) tot ylo eg (p :: a_vis cs) gh ab brk fd tid) z = true.
Proof using .
  intros. unfold in_allow, in_vis, in_sh in *. cbn [a_vis existsb].
  apply orb_true_iff in H. apply orb_true_iff.
  destruct H as [H|H]; [left|right]; apply orb_true_iff; right; exact H.
Qed.

Lemma hid_cons_sub : forall E cs p model a ss tot ylo eg gh ab brk fd tid,
  hid E (ACS ss (a_maps cs) tot ylo eg (p :: a_vis cs) gh ab brk fd tid) model a = true -> hid E cs model a = true.
Proof using .
  intros E cs p model a ss tot ylo eg gh ab brk fd tid H. unfold hid in *.
  apply orb_true_iff in H. apply orb_true_iff. destruct H as [H|H]; [left; exact H|]. right.
  apply negb_true_iff in H. apply negb_true_iff.
  destruct (vis E cs model a) eqn:Hv; [|reflexivity].
  rewrite (vis_mono E cs _ model a (fun z Hz => in_allow_cons E cs p ss tot ylo eg gh ab brk fd tid z Hz) Hv) in H. discriminate.
Qed.

Lemma A_bytes_app : forall l1 l2, A_bytes (l1 ++ l2) = A_bytes l1 + A_bytes l2.
Proof using . intros l1 l2. induction l1; cbn [A_bytes app]; [lia|]. rewrite IHl1. lia. Qed.

Lemma page_allowedb_app_r : forall l1 l2 p, page_allowedb l2 p = true -> page_allowedb (l1 ++ l2) p = true.
Proof using . intros. unfold page_allowedb in *. rewrite existsb_app, H. apply orb_true_r. Qed.

Lemma MInv_app : forall l1 l2 m, MInv l2 m -> eager_used m + A_bytes (l1 ++ l2) <= vm_limit (m_vmmaps m) -> MInv (l1 ++ l2) m.
Proof using .
  intros l1 l2 m [N1 N2 N3 N4 N5] Hb. constructor; try assumption.
  intros p Hp. apply page_allowedb_app_r. apply N3. exact Hp.
Qed.

Lemma in_ivs_true : forall z l, in_ivs z l = true <-> exists iv, In iv l /\ bv_unsigned (fst iv) <= z < bv_unsigned (fst iv) + bv_unsigned (snd iv).
Proof using .
  intros z l. unfold in_ivs. rewrite existsb_exists. split.
  - intros [iv [Hin Hb]]. apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. eauto.
  - intros [iv [Hin Hb]]. exists iv. split; [exact Hin|]. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

Lemma split_lit_denot : forall E e b k, split_lit e = (b, k) ->
  edenot E e = Z_to_bv 64 (bv_unsigned (edenot E b) + k).
Proof using .
  intros E e b k H.
  assert (G : forall e' : expr, edenot E e' = Z_to_bv 64 (bv_unsigned (edenot E e') + 0)).
  { intros e'. rewrite Z.add_0_r. symmetry. apply Z_to_bv_bv_unsigned. }
  unfold split_lit in H.
  destruct e; try (injection H as <- <-; apply G).
  - injection H as <- <-. cbn [edenot]. rewrite u64_lit by (unfold two64; lia). rewrite Z.add_0_l. reflexivity.
  - lazymatch type of H with (match ?o with _ => _ end = _) => destruct o end; try (injection H as <- <-; apply G).
    lazymatch type of H with (match ?y with _ => _ end = _) => destruct y end; try (injection H as <- <-; apply G).
    injection H as <- <-. cbn [edenot]. rewrite alu_add. unfold v_add. apply bv_eq.
    rewrite !Z_to_bv_unsigned, !bv_wrap64_mod. rewrite Z.add_mod_idemp_r by lia. reflexivity.
Qed.

Lemma flat_x_sound : forall E M k b off n,
  know_ok SEGS E M k -> flat_x k b off n = true ->
  0 <= estart E (SA b off) /\ estart E (SA b off) + bv_unsigned (edenot E n) <= 2 ^ 64 /\ 0 < bv_unsigned (edenot E n).
Proof using .
  intros E M k b off n HK H. unfold flat_x in H.
  destruct (base_range k b) as [[lo hi]|] eqn:Hb; [|discriminate].
  destruct (xlo k n) as [nl|] eqn:Hnl; [|discriminate]. destruct (xhi k n) as [nh|] eqn:Hnh; [|discriminate].
  apply andb_prop in H as [H Hn]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. apply Z.ltb_lt in Hn. unfold two64 in H2.
  pose proof (base_range_sound SEGS E M k b lo hi HK Hb). pose proof (xlo_sound SEGS E M k n nl HK Hnl). pose proof (xhi_sound SEGS E M k n nh HK Hnh).
  unfold estart. cbn [a_base a_off]. lia.
Qed.

Lemma u_of_split : forall E e b k, split_lit e = (b, k) ->
  0 <= estart E (SA b k) < 2 ^ 64 -> bv_unsigned (edenot E e) = estart E (SA b k).
Proof using .
  intros E e b k Hs Hr. rewrite (split_lit_denot E e b k Hs). unfold estart in *. cbn [a_base a_off] in *.
  apply u64_lit. lia.
Qed.

Lemma pageup_pagedown_gap : forall a b, a <= b -> pageup b - pagedown a <= b - a + 8190.
Proof using HS KC XB XE XN.
  intros a b H. unfold pageup, pagedown.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma maps_match_exact : forall E ms l,
  no_fog ms = true -> (maps_match E ms l <-> l = map (amap_den E) ms).
Proof using HS XB XE XN nx0.
  intros E ms. induction ms as [|m ms IH]; intros l Hnf; cbn [maps_match map].
  - tauto.
  - cbn [no_fog forallb] in Hnf. apply andb_prop in Hnf as [Hm Hr]. apply negb_true_iff in Hm. rewrite Hm.
    split.
    + intros (l' & -> & Hm'). f_equal. apply (proj1 (IH l' Hr)). exact Hm'.
    + intros ->. exists (map (amap_den E) ms). split; [reflexivity|]. apply (proj2 (IH _ Hr)). reflexivity.
Qed.

Lemma maps_match_In : forall E ms l m,
  maps_match E ms l -> In m ms -> is_fog m = false -> In (amap_den E m) l.
Proof using .
  intros E ms. induction ms as [|m0 ms IH]; intros l m HM Hin Hf; [destruct Hin|].
  cbn [maps_match] in HM. destruct Hin as [<-|Hin].
  - rewrite Hf in HM. destruct HM as (l' & -> & _). left. reflexivity.
  - destruct (is_fog m0).
    + destruct HM as [HM|(iv & l' & -> & _ & HM)]; [exact (IH _ _ HM Hin Hf) | right; exact (IH _ _ HM Hin Hf)].
    + destruct HM as (l' & -> & HM). right. exact (IH _ _ HM Hin Hf).
Qed.

Lemma in_ivs_maps_match : forall E ms l m z,
  maps_match E ms l -> In m ms -> is_fog m = false ->
  bv_unsigned (edenot E (am_base m)) <= z < bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m)) ->
  in_ivs z l = true.
Proof using .
  intros E ms l m z HM Hin Hf Hz. apply (proj2 (in_ivs_true z _)). exists (amap_den E m).
  split; [exact (maps_match_In E ms l m HM Hin Hf) | exact Hz].
Qed.

Lemma maps_match_cons : forall E ms l b n k,
  is_tok_kind k = false -> maps_match E ms l ->
  maps_match E (AM b n k :: ms) ((edenot E b, edenot E n) :: l).
Proof using .
  intros E ms l b n k Hk HM. cbn [maps_match]. unfold is_fog. cbn [am_kind]. rewrite Hk. exists l. split; [reflexivity | exact HM].
Qed.

Lemma maps_match_length : forall E ms l, maps_match E ms l -> (length l <= length ms)%nat.
Proof using .
  intros E ms. induction ms as [|m ms IH]; intros l HM; cbn [maps_match] in HM.
  - subst l. cbn. lia.
  - cbn [length]. destruct (is_fog m).
    + destruct HM as [HM|(iv & l' & -> & _ & HM)]; [pose proof (IH _ HM); lia | cbn; pose proof (IH _ HM); lia].
    + destruct HM as (l' & -> & HM). cbn. pose proof (IH _ HM). lia.
Qed.

Lemma maps_match_rekind : forall E ms l (f : amap -> amap),
  (forall m, am_base (f m) = am_base m /\ am_len (f m) = am_len m /\ is_fog (f m) = is_fog m) ->
  maps_match E ms l -> maps_match E (map f ms) l.
Proof using .
  intros E ms. induction ms as [|m ms IH]; intros l f Hf HM; cbn [maps_match map] in *; [exact HM|].
  destruct (Hf m) as (Hb & Hn & Hk). rewrite Hk. unfold uE, amap_den in *. rewrite Hb, Hn.
  destruct (is_fog m).
  - destruct HM as [HM|(iv & l' & -> & Hsz & HM)]; [left; exact (IH _ f Hf HM) | right].
    exists iv, l'. split; [reflexivity|]. split; [exact Hsz | exact (IH _ f Hf HM)].
  - destruct HM as (l' & -> & HM). exists l'. split; [reflexivity | exact (IH _ f Hf HM)].
Qed.

Lemma filter_all_true : forall {T} (f : T -> bool) l, (forall x, In x l -> f x = true) -> List.filter f l = l.
Proof using .
  intros T f l H. induction l as [|x l IH]; [reflexivity|]. cbn. rewrite (H x (or_introl eq_refl)).
  rewrite IH by (intros y Hy; apply H; right; exact Hy). reflexivity.
Qed.

Lemma aluop_eqb_refl' : forall o, aluop_eqb o o = true.
Proof. intros []; reflexivity. Qed.
Lemma mulop_eqb_refl' : forall o, mulop_eqb o o = true.
Proof. intros []; reflexivity. Qed.
Lemma expr_eqb_refl' : forall e, expr_eqb e e = true.
Proof.
  induction e; cbn; rewrite ?aluop_eqb_refl', ?mulop_eqb_refl', ?IHe1, ?IHe2, ?IHe, ?Z.eqb_refl, ?Nat.eqb_refl, ?Bool.eqb_reflx; reflexivity.
Qed.
Lemma amap_eqb_refl' : forall m, amap_eqb m m = true.
Proof. intros [b l k]. unfold amap_eqb. cbn. rewrite !expr_eqb_refl'. destruct k; reflexivity. Qed.

Lemma map_remove_notin' : forall l (a : word),
  (forall b sz, In (b, sz) l -> b <> a) -> map_remove l a = l.
Proof.
  induction l as [|[b sz] l IH]; intros a H; [reflexivity|].
  unfold map_remove in *. cbn [List.filter fst]. rewrite (bv_eqb_neq b a) by (apply (H b sz); left; reflexivity). cbn [negb].
  f_equal. apply IH. intros b' s' Hin. apply (H b' s'). right. exact Hin.
Qed.

Lemma maps_match_remove : forall E ms l m,
  maps_match E ms l -> In m ms -> is_fog m = false ->
  List.NoDup l ->
  (forall iv, In iv l -> fst iv = edenot E (am_base m) -> iv = amap_den E m) ->
  maps_match E (List.filter (fun m' => negb (amap_eqb m' m)) ms) (map_remove l (edenot E (am_base m))).
Proof using .
  intros E ms. induction ms as [|m0 ms IH]; intros l m HM Hin Hf Hnd Huniq; [destruct Hin|].
  cbn [maps_match] in HM. cbn [List.filter].
  destruct (amap_eqb m0 m) eqn:Heq.
  -
    apply amap_eqb_eq in Heq. subst m0.
    rewrite Hf in HM. destruct HM as (l' & -> & HM). cbn [negb].
    unfold map_remove. cbn [List.filter amap_den fst]. rewrite bv_eqb_refl. cbn [negb].
    inversion Hnd as [|x l0 Hnotin Hnd']; subst.
    assert (Hnotin' : ~ In m ms).
    { intros Hm. apply Hnotin. exact (maps_match_In E ms l' m HM Hm Hf). }
    rewrite (filter_all_true (fun m' => negb (amap_eqb m' m)) ms).
    2:{ intros x Hx. destruct (amap_eqb x m) eqn:Ex; [|reflexivity]. apply amap_eqb_eq in Ex. subst x. exfalso. exact (Hnotin' Hx). }
    fold (map_remove l' (edenot E (am_base m))). rewrite map_remove_notin'; [exact HM|].
    intros b sz Hbs Hb. apply Hnotin. rewrite <- (Huniq (b, sz) (or_intror Hbs) Hb). exact Hbs.
  -
    destruct Hin as [->|Hin]; [rewrite amap_eqb_refl' in Heq; discriminate|].
    cbn [negb maps_match].
    destruct (is_fog m0) eqn:Hf0.
    + destruct HM as [HM|(iv & l' & -> & Hsz & HM)].
      * left. exact (IH _ _ HM Hin Hf Hnd Huniq).
      * inversion Hnd as [|x l0 Hnotin Hnd']; subst.
        assert (Hne : bv_eqb (fst iv) (edenot E (am_base m)) = false).
        { apply bv_eqb_neq. intros Hb. apply Hnotin. rewrite (Huniq iv (or_introl eq_refl) Hb).
          exact (maps_match_In E ms l' m HM Hin Hf). }
        unfold map_remove. cbn [List.filter]. rewrite Hne. cbn [negb]. fold (map_remove l' (edenot E (am_base m))).
        right. exists iv, (map_remove l' (edenot E (am_base m))). split; [reflexivity|]. split; [exact Hsz|].
        apply (IH _ _ HM Hin Hf Hnd'). intros x Hx. apply Huniq. right. exact Hx.
    + destruct HM as (l' & -> & HM).
      inversion Hnd as [|x l0 Hnotin Hnd']; subst.
      assert (Hne : bv_eqb (fst (amap_den E m0)) (edenot E (am_base m)) = false).
      { apply bv_eqb_neq. intros Hb. apply Hnotin. rewrite (Huniq _ (or_introl eq_refl) Hb).
        exact (maps_match_In E ms l' m HM Hin Hf). }
      unfold map_remove. cbn [List.filter]. rewrite Hne. cbn [negb]. fold (map_remove l' (edenot E (am_base m))).
      exists (map_remove l' (edenot E (am_base m))). split; [reflexivity|].
      apply (IH _ _ HM Hin Hf Hnd'). intros x Hx. apply Huniq. right. exact Hx.
Qed.

Lemma in_ivs_map_den : forall E ms m z,
  In m ms ->
  bv_unsigned (edenot E (am_base m)) <= z < bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m)) ->
  in_ivs z (map (amap_den E) ms) = true.
Proof using .
  intros E ms m z Hin Hz. apply (proj2 (in_ivs_true z _)). exists (amap_den E m). split; [apply in_map; exact Hin | exact Hz].
Qed.

Lemma existsb_false_forall : forall {T} (f : T -> bool) l, (forall x, In x l -> f x = false) -> existsb f l = false.
Proof using .
  intros T f l H. induction l as [|x l IH]; [reflexivity|]. cbn [existsb].
  rewrite (H x (or_introl eq_refl)). cbn [orb]. apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma xinside_sh_sound : forall E M k b1 k1 n1 b2 k2 n2,
  know_ok SEGS E M k -> xinside_sh k b1 k1 n1 b2 k2 n2 = true ->
  estart E (SA b2 k2) <= estart E (SA b1 k1) /\ estart E (SA b1 k1) + elenZ E n1 <= estart E (SA b2 k2) + elenZ E n2.
Proof using .
  intros E M k b1 k1 n1 b2 k2 n2 HK H. unfold xinside_sh in H.
  destruct (xinside k b1 k1 n1 b2 k2 n2) eqn:Hx; [exact (xinside_sound SEGS E M k b1 k1 n1 b2 k2 n2 HK Hx)|].
  unfold xinside0 in H.
  lazymatch type of H with (if ?c then _ else _) = _ => destruct c eqn:H1; [|discriminate] end. rename H into H2.
  pose proof (lin_ge0_sound SEGS E M k _ _ HK H1) as A1. pose proof (lin_ge0_sound SEGS E M k _ _ HK H2) as B1.
  cbn [xt_den] in A1, B1. unfold estart, elenZ. cbn [a_base a_off]. lia.
Qed.

Lemma lin_brange_raw_sound : forall E M kn fs c ts lo hi, know_ok SEGS E M kn -> Forall (sfact_ok E) fs ->
  lin_brange_raw kn fs c ts = Some (lo, hi) -> lo <= c + tden E ts <= hi.
Proof using .
  intros E M kn fs c ts lo hi HK Hfs H. unfold lin_brange_raw in H.
  destruct (sum_subst fs ts 0 0 false) as [[ts' [lo0 hi0]] hit] eqn:Hss. destruct hit; [|discriminate].
  pose proof (sum_subst_sound E _ _ _ _ _ _ _ _ _ Hfs Hss) as [A1 B1].
  destruct (lin_range (erange kn) c ts') as [[l h]|] eqn:Hlr; [|discriminate]. injection H as <- <-.
  pose proof (lin_range_sound E (erange kn) (fun a lo hi Ha => erange_sound SEGS E M kn a lo hi HK Ha) _ _ _ _ Hlr) as Hb.
  lia.
Qed.

Lemma ivl_meet_sound : forall (v : Z) a b,
  (forall lo hi, a = Some (lo, hi) -> lo <= v <= hi) -> (forall lo hi, b = Some (lo, hi) -> lo <= v <= hi) ->
  forall lo hi, ivl_meet a b = Some (lo, hi) -> lo <= v <= hi.
Proof using .
  intros v a b Ha Hb lo hi H. unfold ivl_meet in H.
  destruct a as [[l1 h1]|]; destruct b as [[l2 h2]|]; cbn in H; try discriminate; injection H as <- <-.
  - pose proof (Ha l1 h1 eq_refl). pose proof (Hb l2 h2 eq_refl). lia.
  - exact (Ha _ _ eq_refl).
  - exact (Hb _ _ eq_refl).
Qed.

Lemma meet_each_sound : forall E M kn c ts, know_ok SEGS E M kn ->
  forall fs acc, Forall (sfact_ok E) fs ->
  (forall lo hi, acc = Some (lo, hi) -> lo <= c + tden E ts <= hi) ->
  forall lo hi, meet_each kn c ts fs acc = Some (lo, hi) -> lo <= c + tden E ts <= hi.
Proof using .
  intros E M kn c ts HK fs. induction fs as [|f r IH]; intros acc Hfs Hacc lo hi H; cbn [meet_each] in H.
  - exact (Hacc lo hi H).
  - apply Forall_cons_iff in Hfs as [Hf Hr].
    refine (IH _ Hr _ lo hi H).
    apply ivl_meet_sound; [exact Hacc|].
    intros l h Hl. exact (lin_brange_raw_sound E M kn [f] c ts l h HK ltac:(constructor; [exact Hf | constructor]) Hl).
Qed.

Lemma lin_brange_each_sound : forall E M kn e lo hi, know_ok SEGS E M kn -> lin_brange_each kn e = Some (lo, hi) ->
  lo <= bv_unsigned (edenot E e) <= hi.
Proof using .
  intros E M kn e lo hi HK H. unfold lin_brange_each in H.
  pose proof (sum_facts_sound SEGS E M kn kn HK HK) as Hfs.
  destruct (meet_each kn (fst (lin_of e)) (snd (lin_of e)) (sum_facts kn kn)
              (lin_brange_raw kn (sum_facts kn kn) (fst (lin_of e)) (snd (lin_of e)))) as [[l h]|] eqn:Hm; [|discriminate].
  destruct (Z.leb 0 l && Z.ltb h two64)%bool eqn:Hc; [|discriminate]. injection H as <- <-.
  apply andb_prop in Hc as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. unfold two64 in H2.
  pose proof (meet_each_sound E M kn _ _ HK _ _ Hfs (fun lo hi Ha => lin_brange_raw_sound E M kn _ _ _ lo hi HK Hfs Ha) l h Hm) as Hb.
  pose proof (lin_of_sound E e) as [q Hq]. unfold lden, AX2S.uE in Hq.
  pose proof (u64_range (edenot E e)). nia.
Qed.

Lemma xhi_each_sound : forall E M kn e h, know_ok SEGS E M kn -> xhi_each kn e = Some h -> bv_unsigned (edenot E e) <= h.
Proof using .
  intros E M kn e h HK H. unfold xhi_each in H.
  destruct (xhi kn e) as [h1|] eqn:H1; destruct (lin_brange_each kn e) as [[l2 h2]|] eqn:H2; try discriminate; injection H as <-.
  - pose proof (xhi_sound SEGS E M kn e h1 HK H1). pose proof (lin_brange_each_sound E M kn e l2 h2 HK H2). lia.
  - exact (xhi_sound SEGS E M kn e h1 HK H1).
  - exact (proj2 (lin_brange_each_sound E M kn e l2 h2 HK H2)).
Qed.

Lemma xlo_each_sound : forall E M kn e l, know_ok SEGS E M kn -> xlo_each kn e = Some l -> l <= bv_unsigned (edenot E e).
Proof using .
  intros E M kn e l HK H. unfold xlo_each in H.
  destruct (xlo kn e) as [l1|] eqn:H1; destruct (lin_brange_each kn e) as [[l2 h2]|] eqn:H2; try discriminate; injection H as <-.
  - pose proof (xlo_sound SEGS E M kn e l1 HK H1). pose proof (lin_brange_each_sound E M kn e l2 h2 HK H2). lia.
  - exact (xlo_sound SEGS E M kn e l1 HK H1).
  - exact (proj1 (lin_brange_each_sound E M kn e l2 h2 HK H2)).
Qed.

Lemma flat_xe_sound : forall E M k b off n,
  know_ok SEGS E M k -> flat_xe k b off n = true ->
  0 <= estart E (SA b off) /\ estart E (SA b off) < 2 ^ 64 /\ estart E (SA b off) + bv_unsigned (edenot E n) <= 2 ^ 64.
Proof using .
  intros E M k b off n HK H. unfold flat_xe in H.
  destruct (base_range k b) as [[lo hi]|] eqn:Hb; [|discriminate].
  destruct (xlo_each k n) as [nl|] eqn:Hnl; [|discriminate]. destruct (xhi_each k n) as [nh|] eqn:Hnh; [|discriminate].
  apply andb_prop in H as [H Hn]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2. apply Z.leb_le in H3. apply Z.leb_le in Hn. unfold two64 in H2, H3.
  pose proof (base_range_sound SEGS E M k b lo hi HK Hb). pose proof (xlo_each_sound E M k n nl HK Hnl). pose proof (xhi_each_sound E M k n nh HK Hnh).
  unfold estart. cbn [a_base a_off]. lia.
Qed.

Lemma flat_x_or_e_sound : forall E M k b off n,
  know_ok SEGS E M k -> (flat_x k b off n || flat_xe k b off n)%bool = true ->
  0 <= estart E (SA b off) /\ estart E (SA b off) + bv_unsigned (edenot E n) <= 2 ^ 64 /\ estart E (SA b off) < 2 ^ 64.
Proof using .
  intros E M k b off n HK H. apply orb_prop in H as [H|H].
  - destruct (flat_x_sound E M k b off n HK H) as (F1 & F2 & F3). split; [exact F1|]. split; [exact F2| lia].
  - destruct (flat_xe_sound E M k b off n HK H) as (F1 & F2 & F3). split; [exact F1|]. split; [exact F3 | exact F2].
Qed.

Lemma shd_end_ok_sound : forall E M k b n, know_ok SEGS E M k -> shd_end_ok k b n = true ->
  bv_unsigned (edenot E b) + bv_unsigned (edenot E n) <= 2 ^ 47.
Proof using .
  intros E M k b n HK Hs. unfold shd_end_ok in Hs.
  destruct (xhi k b) as [h|] eqn:Xh; destruct (xhi k n) as [m|] eqn:Xm.
  - destruct (Z.leb (h + m) (2 ^ 47)) eqn:Hhm.
    + apply Z.leb_le in Hhm. pose proof (xhi_sound SEGS E _ k b h HK Xh). pose proof (xhi_sound SEGS E _ k n m HK Xm). lia.
    + pose proof (lin_ge0_sound SEGS E _ k _ _ HK Hs) as X. cbn [xt_den] in X. rewrite edenot_lit, u_lit64, Z.mod_small in X by (unfold two64; lia). lia.
  - pose proof (lin_ge0_sound SEGS E _ k _ _ HK Hs) as X. cbn [xt_den] in X. rewrite edenot_lit, u_lit64, Z.mod_small in X by (unfold two64; lia). lia.
  - pose proof (lin_ge0_sound SEGS E _ k _ _ HK Hs) as X. cbn [xt_den] in X. rewrite edenot_lit, u_lit64, Z.mod_small in X by (unfold two64; lia). lia.
  - pose proof (lin_ge0_sound SEGS E _ k _ _ HK Hs) as X. cbn [xt_den] in X. rewrite edenot_lit, u_lit64, Z.mod_small in X by (unfold two64; lia). lia.
Qed.

Lemma vis_add_sound : forall E cs b n k cs2 R FULL model,
  vis_add A LIMIT cs b n k = Some cs2 ->
  cs_ok E cs R FULL model ->
  know_ok SEGS E (Mr E cs2 model FULL) k ->
  cs_ok E cs2 R FULL model.
Proof using HS KC SHADOW_ok XB XE XN.
  intros E cs b n k cs2 R FULL model Hv HC HKk.
  rewrite vis_add_eq in Hv.   unfold vis_add_ref in Hv.
  destruct (split_lit b) as [bb bk] eqn:Hsplit.
  destruct (shadow_of A (kn cs) b n) as [[sb sk] sn] eqn:Hsh.
  destruct (xhi (kn cs) n) as [nhi|] eqn:Hnhi; [|discriminate].
  match type of Hv with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
  injection Hv as <-.
  apply andb_prop in Hc as [Hc Hbudget]. apply andb_prop in Hc as [Hc Hswoff]. apply andb_prop in Hc as [Hc Hapg]. apply andb_prop in Hc as [Hc Hapart]. apply andb_prop in Hc as [Hc Hvn].
  apply andb_prop in Hc as [Hc Hvb]. apply andb_prop in Hc as [Hc Hflat]. apply andb_prop in Hc as [Halb Haln].
  apply Z.leb_le in Hbudget.
  pose proof (co_know _ _ _ _ _ HC) as HK.
  pose proof (xhi_sound SEGS E _ (kn cs) n nhi HK Hnhi) as Hnhi'.
  destruct (flat_x_sound E _ (kn cs) bb bk n HK Hflat) as (Fb1 & Fb2 & Fb3).
  pose proof (u_of_split E b bb bk Hsplit ltac:(lia)) as Ub.
  set (cs2 := ACS _ _ _ _ _ _ _ _ _ _ _).

  assert (SUB : forall a, hid E cs2 model a = true -> hid E cs model a = true).
  { intros a. apply hid_cons_sub. }

  assert (HA : allowA E cs2 = allow1 E (b, n) ++ allowA E cs) by reflexivity.
  assert (Hcost : A_bytes (allow1 E (b, n)) <= vis_cost nhi).
  { unfold allow1, vis_cost. cbn [A_bytes fst snd]. unfold sh_lo, sh_hi. cbn [fst snd].
    pose proof (u64_range (edenot E b)) as Rb. pose proof (u64_range (edenot E n)) as Rn. unfold uE in *.
    pose proof (pageup_pagedown_gap (bv_unsigned (edenot E b)) (bv_unsigned (edenot E b) + bv_unsigned (edenot E n)) ltac:(lia)) as G1.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    pose proof (pageup_pagedown_gap (shadow_off A + bv_unsigned (edenot E b) / 8)
                  (shadow_off A + (bv_unsigned (edenot E b) + bv_unsigned (edenot E n)) / 8) ltac:(lia)) as G2.
    assert (G3 : (bv_unsigned (edenot E b) + bv_unsigned (edenot E n)) / 8 - bv_unsigned (edenot E b) / 8 <= nhi / 8 + 1) by lia.
    lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }

  assert (HKsh : know_ok SEGS E (Mr E cs2 model FULL) (shadow_facts A (kn cs) (a_maps cs) b n)).
  { unfold shadow_facts. rewrite Hsh.
    destruct (find_containing_sh (kn cs) (a_maps cs) [KRWLAZY] sb sk sn) as [m|] eqn:Hf; [|constructor].
    unfold find_containing_sh in Hf. apply find_some in Hf as [Hmin Hmb]. apply andb_prop in Hmb as [Hkind Hins].
    apply andb_prop in Hkind as [Hnf Hkind]. apply negb_true_iff in Hnf.
    cbn [existsb] in Hkind. rewrite orb_false_r in Hkind. apply mkind_eqb_eq in Hkind.
    pose proof (xinside_sh_sound E _ (kn cs) sb sk sn (am_base m) 0 (am_len m) HK Hins) as [I1 I2].

    assert (Hmv : In (amap_den E m) (vm_maps (m_vmmaps model))) by (eapply maps_match_In; [exact (co_maps _ _ _ _ _ HC) | exact Hmin | exact Hnf]).
    pose proof (proj1 (Forall_forall _ _) (co_bounds _ _ _ _ _ HC) _ Hmv) as (B1 & B2 & B3 & B4 & B5 & B6). cbn [amap_den fst snd] in B1, B2, B3, B4, B5, B6.
    pose proof (alloc_top_lt64 (m_vmmaps model)) as ATL.
    unfold estart in I1, I2. cbn [a_base a_off] in I1, I2. rewrite Z.add_0_r in I1, I2.
    pose proof (u64_range (edenot E (am_base m))) as Rmb.

    unfold shadow_of in Hsh.
    destruct (split_lit (eadd (mkSrl (kn cs) b 3) (ELit (shadow_off A)))) as [sb' sk'] eqn:Hss. injection Hsh as -> -> <-.
    assert (Usn : elenZ E (mkSrl (kn cs) n 3) = bv_unsigned (edenot E n) / 8).
    { unfold elenZ. rewrite (mkSrl_denot SEGS E _ (kn cs) n 3 (Z_to_bv 64 3) HK) by (rewrite u64_lit by lia; reflexivity).
      rewrite u_srl64. rewrite u64_lit by lia. reflexivity. }
    unfold elenZ in I2. pose proof (u64_range (edenot E (mkSrl (kn cs) n 3))) as Rsn.
    pose proof SHADOW_ok as SO. unfold shadow_ok in SO. pose proof (u64_range (edenot E b)) as Rb.
    set (S0 := estart E (SA sb sk)) in *.
    assert (ES0 : S0 = bv_unsigned (edenot E sb) + sk) by reflexivity.
    assert (HS0 : S0 = shadow_off A + bv_unsigned (edenot E b) / 8).
    { pose proof (split_lit_denot E _ sb sk Hss) as D. unfold eadd in D. rewrite mkAlu_denot in D. cbn [edenot] in D.
      apply (f_equal bv_unsigned) in D. rewrite u_add64 in D.
      rewrite (mkSrl_denot SEGS E _ (kn cs) b 3 (Z_to_bv 64 3) HK) in D by (rewrite u64_lit by lia; reflexivity).
      rewrite u_srl64 in D.
      unfold S0, estart in *. cbn [a_base a_off] in *.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
      rewrite !u64_lit in D by (unfold CEIL in *; lia).
      change (2 ^ (3 mod 64)) with 8 in D.
      rewrite (Z.mod_small (bv_unsigned (edenot E b) / 8 + shadow_off A)) in D by (unfold CEIL, KHI in *; lia).
      lia.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }

    assert (BYTE : forall i, 0 <= i < elenZ E (mkSrl (kn cs) n 3) ->
              Mr E cs2 model FULL (Z_to_bv 64 (S0 + i)) = Some (Z_to_bv 8 0)).
    { intros i Hi. rewrite Usn in Hi.
      set (z := S0 + i).
      assert (Hz : 0 <= z < 2 ^ 64).
      { unfold z. rewrite ES0. pose proof Usn as U2. unfold elenZ in U2. clear - Hi I1 I2 B6 ATL Rsn Rmb Rb U2.
        Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
        lia.
        Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
      assert (Zin : bv_unsigned (edenot E (am_base m)) <= z < bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m))
                    /\ z < alloc_top (m_vmmaps model) /\ (z < img_lo A \/ img_hi A <= z) /\ S0 <= z < S0 + bv_unsigned (edenot E n) / 8).
      { unfold z. rewrite ES0. pose proof Usn as U2. unfold elenZ in U2. clear - Hi I1 I2 B5 B6 Rsn Rmb Rb U2.
        Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
        lia.
        Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
      clearbody z. destruct Zin as (Z1 & Z2 & Z3 & Z4).
      set (a := Z_to_bv 64 z). assert (Ua : bv_unsigned a = z) by (unfold a; apply u64_lit; exact Hz).
      assert (Hm1 : in_ivs (bv_unsigned a) (vm_maps (m_vmmaps model)) = true).
      { eapply in_ivs_maps_match; [exact (co_maps _ _ _ _ _ HC) | exact Hmin | exact Hnf |]. rewrite Ua. exact Z1. }
      destruct (proj1 (Forall_forall _ _) (co_kinds _ _ _ _ _ HC) m Hmin Hkind a ltac:(rewrite Ua; exact Z1)) as [Hna Hlz].
      assert (Hargh : argH E a = false).
      { destruct (argH E a) eqn:Ha; [|reflexivity]. pose proof (co_argh _ _ _ _ _ HC a Ha). lia. }
      assert (Hvis2 : hid E cs2 model a = false).
      { unfold hid. rewrite Hargh. cbn [orb]. apply negb_false_iff. unfold vis.
        rewrite Hm1, Hna, Hlz. cbn [negb andb].
        assert (Hsh2 : in_sh E cs2 (bv_unsigned a) = true).
        { unfold in_sh. cbn [cs2 a_vis existsb]. unfold sh_lo, sh_hi. cbn [fst snd]. unfold uE.
          rewrite Ua. apply orb_true_iff. left. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt].
          - lia.
          - Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
            Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
        unfold in_allow. rewrite Hsh2. rewrite !orb_true_r. reflexivity. }
      assert (Hhid1 : hid E cs model a = true).
      { unfold hid. rewrite Hargh. cbn [orb]. apply negb_true_iff. unfold vis.
        rewrite Hm1, Hna, Hlz. cbn [negb andb].
        assert (Hh : in_hull A (bv_unsigned a) = false).
        { unfold in_hull. rewrite Ua. apply andb_false_iff. destruct Z3; [left; apply Z.leb_gt | right; apply Z.ltb_ge]; lia. }
        assert (Hc : (alloc_top (m_vmmaps model) <=? bv_unsigned a) = false) by (apply Z.leb_gt; rewrite Ua; lia).
        rewrite Hh, Hc. cbn [orb].

        assert (Hold : in_allow E cs (bv_unsigned a) = false).
        { unfold in_allow. apply orb_false_iff.
          assert (P : forall p, In p (a_vis cs) ->
                    ((uE E (fst p) <=? bv_unsigned a) && (bv_unsigned a <? uE E (fst p) + uE E (snd p)))%bool = false
                    /\ ((sh_lo E p <=? bv_unsigned a) && (bv_unsigned a <? sh_hi E p))%bool = false).
          { intros p Hp. pose proof (proj1 (forallb_forall _ _) Hapart p Hp) as Hpp. cbv beta in Hpp.
            destruct (split_lit (fst p)) as [pb pk] eqn:Hps.
            apply andb_prop in Hpp as [Hpp Hap2]. apply andb_prop in Hpp as [Hpf Hap1].
            destruct (flat_x_or_e_sound E _ (kn cs) pb pk (snd p) HK Hpf) as (Fp1 & Fp2 & Fp3).
            pose proof (u_of_split E (fst p) pb pk Hps ltac:(lia)) as Up.
            assert (A1 : estart E (SA bb bk) + elenZ E n <= estart E (SA pb pk)
                         \/ estart E (SA pb pk) + elenZ E (snd p) <= estart E (SA bb bk)).
            { apply orb_prop in Hap1 as [Hap1|Hsl]; [exact (ranges_apart_x_sound SEGS E _ (kn cs) _ _ _ _ _ _ HK Hap1)|].

              unfold slice_ok in Hsl.
              repeat match type of Hsl with (_ && _)%bool = true => apply andb_prop in Hsl as [Hsl ?X] end.
              match goal with H1 : expr_eqb _ e_band = true, H2 : Z.leb 12 (ealign (kn cs) (fst p)) = true,
                              H3 : (match xhi_each (kn cs) (snd p) with Some _ => _ | None => false end) = true,
                              H4 : Z.leb 12 (ealign (kn cs) b) = true, H5 : Z.leb 12 (ealign (kn cs) n) = true,
                              H6 : ranges_apart_x (kn cs) bb bk n e_band 0 _ = true |- _ =>
                rename H1 into Seq; rename H2 into Sal; rename H3 into Sxe; rename H4 into Sab; rename H5 into San; rename H6 into Sbd end.
              apply expr_eqb_eq in Seq. apply Z.leb_le in Sal, Sab, San.
              destruct (xhi_each (kn cs) (snd p)) as [h|] eqn:Hxe; [|discriminate]. apply Z.ltb_lt in Sxe.
              pose proof (xhi_each_sound E _ (kn cs) (snd p) h HK Hxe) as Nh.
              pose proof (band_alloc_top E cs R FULL model HC) as BT. pose proof (alloc_top_cs E cs R FULL model HC) as AT.
              destruct (cs_isp E cs R FULL model HC) as [_ [Hlo _]].
              pose proof (ranges_apart_x_sound SEGS E _ (kn cs) _ _ _ _ _ _ HK Sbd) as X. rewrite <- Ub in X.
              unfold estart, elenZ in X. cbn [a_base a_off edenot] in X. rewrite u_lit64 in X. rewrite Z.add_0_r in X.
              unfold uE in BT. rewrite BT in X. unfold BANDLEN, ATOPMAX, CEIL, two64, alloc_top, stack_max_size, sp_window_lo in *.
              rewrite (Z.mod_small 0x80800000) in X by lia.

              assert (Hse : bv_unsigned (edenot E (fst p)) + bv_unsigned (edenot E (snd p)) = bv_unsigned (edenot E e_band)).
              { pose proof (u64_range (edenot E (fst p))) as R1. pose proof (u64_range (edenot E (snd p))) as R2.
                rewrite <- Up in Fp2.
                assert (Hd : bv_unsigned (edenot E e_band) = (bv_unsigned (edenot E (fst p)) + bv_unsigned (edenot E (snd p))) mod 2 ^ 64).
                { rewrite <- Seq. unfold eadd. rewrite mkAlu_denot. cbn [edenot]. rewrite u_add64. reflexivity. }
                destruct (Z.eq_dec (bv_unsigned (edenot E (fst p)) + bv_unsigned (edenot E (snd p))) (2 ^ 64)) as [Eq|Ne].
                - exfalso. rewrite Eq, Z_mod_same_full in Hd. lia.
                - rewrite Hd. symmetry. apply Z.mod_small. lia. }
              destruct (ealign_sound SEGS E _ (kn cs) (fst p) HK) as [_ EP]. destruct (ealign_sound SEGS E _ (kn cs) b HK) as [_ EB].
              destruct (ealign_sound SEGS E _ (kn cs) n HK) as [_ EN].
              assert (D12 : forall e, 12 <= ealign (kn cs) e -> (2 ^ 12 | 2 ^ ealign (kn cs) e))
                by (intros e He; exists (2 ^ (ealign (kn cs) e - 12)); rewrite <- Z.pow_add_r by lia; f_equal; lia).
              destruct (Z.divide_trans _ _ _ (D12 _ Sal) EP) as [qp Hqp]. destruct (Z.divide_trans _ _ _ (D12 _ Sab) EB) as [qb Hqb].
              destruct (Z.divide_trans _ _ _ (D12 _ San) EN) as [qn Hqn]. change (2 ^ 12) with 4096 in *.
              unfold elenZ. rewrite <- Up, <- Ub.
              destruct X as [X|X]; [left|right]; nia. }
            match type of Hap2 with (ranges_apart_x _ ?b1 ?k1 ?n1 ?b2 ?k2 ?n2 || _)%bool = true =>
              assert (A2 : estart E (SA b1 k1) + elenZ E n1 <= estart E (SA b2 k2) \/ estart E (SA b2 k2) + elenZ E n2 <= estart E (SA b1 k1)) end.
            { apply orb_prop in Hap2 as [Hap2|Hap2]; [exact (ranges_apart_x_sound SEGS E _ (kn cs) _ _ _ _ _ _ HK Hap2)|].

              unfold shadow_apart_each in Hap2. destruct (xhi_each (kn cs) (snd p)) as [h|] eqn:Hxe; [|discriminate].
              apply andb_prop in Hap2 as [Hh99 Hap2]. apply Z.ltb_lt in Hh99.
              pose proof (xhi_each_sound E _ (kn cs) (snd p) h HK Hxe) as Nh99. pose proof (u64_range (edenot E (snd p))) as Rn99.
              pose proof (ranges_apart_x_sound SEGS E _ (kn cs) _ _ _ _ _ _ HK Hap2) as X99.
              rewrite (elenZ_lit E h) in X99 by (unfold two64 in Hh99; lia). unfold elenZ in *. lia. }
            fold S0 in A2. unfold elenZ in A1, A2. rewrite Usn in A2 |- * || idtac.
            change (elenZ E (mkSrl (kn cs) n 3)) with (bv_unsigned (edenot E (mkSrl (kn cs) n 3))) in Hi |- * || idtac.
            unfold sh_lo, sh_hi, uE. rewrite Up, Ua. rewrite <- Ub in A1.
            Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
            pose proof Usn as U'. unfold elenZ in U'. rewrite ?U' in A2.
            split; apply andb_false_iff.
            - destruct A2 as [A2|A2]; [left; apply Z.leb_gt | right; apply Z.ltb_ge]; lia.
            - destruct A1 as [A1|A1]; [left; apply Z.leb_gt | right; apply Z.ltb_ge]; lia.
            Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
          unfold in_vis, in_sh. split; apply existsb_false_forall; intros p Hp; [exact (proj1 (P p Hp)) | exact (proj2 (P p Hp))]. }
        rewrite Hold. reflexivity. }
      assert (Hsw : in_sw (bv_unsigned a) = true).
      { pose proof (shd_end_ok_sound E _ (kn cs) b n HK Hapg) as Hend. unfold in_sw. rewrite Ua.
        unfold sw_off_ok in Hswoff. apply andb_prop in Hswoff as [W1 W2]. apply Z.leb_le in W1. apply Z.leb_le in W2.
        unfold SW_LO, KHI in *.
        Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
        apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
        Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
      unfold Mr, mrestrict. rewrite Hvis2.
      apply (co_zero _ _ _ _ _ HC a Hhid1 Hm1 Hna Hlz (or_intror Hsw)). }
    assert (Hfl : flat E (SA sb sk) (elenZ E (mkSrl (kn cs) n 3))).
    { unfold flat. fold S0. rewrite Usn. unfold CEIL in *.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
    constructor; [|constructor; [|constructor]].
    -   cbn [kentry_ok]. split; [exact Hfl|]. intros d w Hd Hdw.
      pose proof Hfl as (F1 & F2 & F3 & F4). fold S0 in F1, F2, F3, F4. fold S0.
      assert (ES1 : S0 = estart E (SA sb sk)) by reflexivity.
      destruct w as [|w']; [reflexivity|].
      apply store_ok_of_all; [rewrite u64_lit by lia; lia|].
      intros x Hx. rewrite u64_lit in Hx by lia.
      unfold wview. replace x with (Z_to_bv 64 (S0 + (bv_unsigned x - S0))) by (apply bv_eq; rewrite u64_lit; pose proof (u64_range x); lia).
      rewrite (BYTE (bv_unsigned x - S0)) by lia. discriminate.
    -   cbn [kentry_ok]. split; [exact Hfl|]. intros i Hi. fold S0. apply BYTE. exact Hi. }
  destruct HC. constructor; cbn [cs2 a_ss a_maps a_totsz a_ylo a_eager a_vis a_abytes a_brk a_fd a_tidset kn mk_ss s_regs s_log s_know];
    try assumption; try reflexivity.
  -
    apply Forall_app. split; [exact HKsh | exact HKk].
  -   rewrite HA, A_bytes_app. lia.
  -   rewrite HA. apply MInv_app; [exact co_minv0|]. rewrite A_bytes_app. pose proof co_limit0. lia.
  -   intros a Ha. apply co_zero0. apply SUB. exact Ha.
Qed.

Lemma kwr_in_sound : forall k b o n, kwr_in k b o n = true -> In (KWr (SA b o) n) k.
Proof using .
  intros k b o n H. unfold kwr_in in H. apply existsb_exists in H as (K & Hin & HK).
  destruct K as [| | | | | | [b' o'] n'| | |]; try discriminate.
  apply andb_prop in HK as [HK Hn]. apply andb_prop in HK as [Hb Ho].
  apply expr_eqb_eq in Hb. apply Z.eqb_eq in Ho. apply expr_eqb_eq in Hn. subst. exact Hin.
Qed.

Lemma kwr_union_ok : forall E M b1 o1 n1 b2 o2 n2,
  kentry_ok SEGS E M (KWr (SA b1 o1) n1) -> kentry_ok SEGS E M (KWr (SA b2 o2) n2) ->
  eaddz (eadd b1 n1) o1 = eaddz b2 o2 ->
  0 <= estart E (SA b1 o1) -> estart E (SA b1 o1) + bv_unsigned (edenot E (eadd n1 n2)) <= 2 ^ 64 ->
  kentry_ok SEGS E M (KWr (SA b1 o1) (eadd n1 n2)).
Proof using .
  intros E M b1 o1 n1 b2 o2 n2 F1 F2 Heq U0 U1.
  cbn [kentry_ok] in F1, F2. destruct F1 as [FL1 W1]. destruct F2 as [FL2 W2].
  unfold flat in FL1, FL2.
  assert (EL : bv_unsigned (edenot E (eadd n1 n2)) = (bv_unsigned (edenot E n1) + bv_unsigned (edenot E n2)) mod 2 ^ 64).
  { unfold eadd. rewrite mkAlu_denot. cbn [edenot]. rewrite u_add64. reflexivity. }
  assert (EADJ : (estart E (SA b1 o1) + bv_unsigned (edenot E n1)) mod 2 ^ 64 = estart E (SA b2 o2) mod 2 ^ 64).
  { pose proof (f_equal (fun e => bv_unsigned (edenot E e)) Heq) as Q. cbv beta in Q.
    unfold eaddz, eadd in Q. rewrite !mkAlu_denot in Q. cbn [edenot] in Q. rewrite !u_add64, !u_lit64 in Q.
    unfold estart. cbn [a_base a_off]. unfold two64 in Q.
    rewrite Zplus_mod_idemp_l in Q. rewrite Zplus_mod_idemp_r in Q. rewrite Zplus_mod_idemp_r in Q.
    replace (bv_unsigned (edenot E b1) + o1 + bv_unsigned (edenot E n1)) with (bv_unsigned (edenot E b1) + bv_unsigned (edenot E n1) + o1) by lia. exact Q. }
  pose proof (u64_range (edenot E n1)) as RN1. pose proof (u64_range (edenot E n2)) as RN2.
  assert (HLle : bv_unsigned (edenot E (eadd n1 n2)) <= bv_unsigned (edenot E n1) + bv_unsigned (edenot E n2)).
  { rewrite EL. apply Z.mod_le; lia. }
  pose proof (u64_range (edenot E (eadd n1 n2))) as RNU.
  unfold elenZ in *.
  cbn [kentry_ok]. split.
  - unfold flat. unfold elenZ. lia.
  - unfold elenZ. intros d w Hd Hdw. destruct w as [|w']; [reflexivity|].
    assert (Ha : bv_unsigned (Z_to_bv 64 (estart E (SA b1 o1) + d)) = estart E (SA b1 o1) + d) by (apply u64_lit; lia).
    apply store_ok_of_all; [rewrite Ha; lia|]. intros x Hx. rewrite Ha in Hx. pose proof (u64_range x) as Rx.
    destruct (Z.lt_ge_cases (bv_unsigned x) (estart E (SA b1 o1) + bv_unsigned (edenot E n1))) as [In1|In2].
    + assert (Hw : RiscvSemantics.store_ok SEGS M (Z_to_bv 64 (estart E (SA b1 o1) + (bv_unsigned x - estart E (SA b1 o1)))) 1 = true) by (apply W1; lia).
      replace (estart E (SA b1 o1) + (bv_unsigned x - estart E (SA b1 o1))) with (bv_unsigned x) in Hw by lia. rewrite Z_to_bv_bv_unsigned in Hw.
      apply (store_ok_all SEGS _ 1 x ltac:(cbn; lia) Hw). cbn. lia.
    + assert (NW : estart E (SA b1 o1) + bv_unsigned (edenot E n1) < 2 ^ 64) by lia.
      assert (ES : estart E (SA b1 o1) + bv_unsigned (edenot E n1) = estart E (SA b2 o2)).
      { rewrite (Z.mod_small (estart E (SA b1 o1) + bv_unsigned (edenot E n1))) in EADJ by lia.
        rewrite (Z.mod_small (estart E (SA b2 o2))) in EADJ by lia. exact EADJ. }
      assert (Hw : RiscvSemantics.store_ok SEGS M (Z_to_bv 64 (estart E (SA b2 o2) + (bv_unsigned x - estart E (SA b2 o2)))) 1 = true) by (apply W2; lia).
      replace (estart E (SA b2 o2) + (bv_unsigned x - estart E (SA b2 o2))) with (bv_unsigned x) in Hw by lia. rewrite Z_to_bv_bv_unsigned in Hw.
      apply (store_ok_all SEGS _ 1 x ltac:(cbn; lia) Hw). cbn. lia.
Qed.

Lemma kwrjoin_sound : forall cs b1 o1 n1 b2 o2 n2 cs' E R FULL model,
  cs_ok E cs R FULL model -> node_kwrjoin cs b1 o1 n1 b2 o2 n2 = Some cs' -> cs_ok E cs' R FULL model /\ pc cs' = pc cs.
Proof using .
  intros cs b1 o1 n1 b2 o2 n2 cs' E R FULL model HC H. unfold node_kwrjoin in H.
  destruct (kwr_in (kn cs) b1 o1 n1 && kwr_in (kn cs) b2 o2 n2 && expr_eqb (eaddz (eadd b1 n1) o1) (eaddz b2 o2)
            && flat_x (kn cs) b1 o1 (eadd n1 n2))%bool eqn:Hc; [|discriminate].
  injection H as <-.
  apply andb_prop in Hc as [Hc Hfl]. apply andb_prop in Hc as [Hc Heq]. apply andb_prop in Hc as [Hk1 Hk2].
  apply kwr_in_sound in Hk1. apply kwr_in_sound in Hk2. apply expr_eqb_eq in Heq.
  pose proof (co_know _ _ _ _ _ HC) as HK.
  destruct (flat_x_sound E _ (kn cs) b1 o1 (eadd n1 n2) HK Hfl) as (U0 & U1 & U2).
  split; [|reflexivity]. unfold add_kn. apply cs_ok_set_kn; [exact HC|]. constructor; [|exact HK].
  exact (kwr_union_ok E _ b1 o1 n1 b2 o2 n2 (proj1 (Forall_forall _ _) HK _ Hk1) (proj1 (Forall_forall _ _) HK _ Hk2) Heq U0 U1).
Qed.

Lemma find_kwr_at_sound : forall k e b2 o2 n2, find_kwr_at k e = Some (b2, o2, n2) -> In (KWr (SA b2 o2) n2) k /\ e = eaddz b2 o2.
Proof using .
  intros k e b2 o2 n2. induction k as [|K rest IH]; intros H; [discriminate|]. cbn [find_kwr_at] in H.
  destruct K as [| | | | | | [b' o'] n'| | |]; try (destruct (IH H) as [Hin He]; split; [right; exact Hin | exact He]).
  destruct (expr_eqb e (eaddz b' o')) eqn:Hq.
  - injection H as <- <- <-. apply expr_eqb_eq in Hq. split; [left; reflexivity | exact Hq].
  - destruct (IH H) as [Hin He]. split; [right; exact Hin | exact He].
Qed.

Lemma kwr_join_first_ok : forall E M M' k sf,
  know_ok SEGS E M k -> know_ok SEGS E M' sf -> know_ok SEGS E M' (kimg_clip A k) -> know_ok SEGS E M' (kwr_join_first k sf).
Proof using .
  intros E M M' k sf HK HSF HKC. unfold kwr_join_first.
  destruct sf as [|F rest]; [constructor|].
  destruct F as [| | | | | | [b1 o1] n1| | |]; try constructor.
  destruct (find_kwr_at k (eaddz (eadd b1 n1) o1)) as [[[b2 o2] n2]|] eqn:Hf; [|constructor].
  destruct (flat_x k b1 o1 (eadd n1 n2)) eqn:Hfl; [|constructor].
  destruct (find_kwr_at_sound k _ b2 o2 n2 Hf) as [Hin Heq].
  destruct (flat_x_sound E M k b1 o1 (eadd n1 n2) HK Hfl) as (U0 & U1 & U2).
  assert (Hin' : In (KWr (SA b2 o2) n2) (kimg_clip A k)) by (unfold kimg_clip; apply filter_In; split; [exact Hin | reflexivity]).
  constructor; [|constructor].
  apply (kwr_union_ok E M' b1 o1 n1 b2 o2 n2); [exact (proj1 (Forall_forall _ _) HSF _ (or_introl eq_refl)) | exact (proj1 (Forall_forall _ _) HKC _ Hin') | exact Heq | exact U0 | exact U1].
Qed.

Lemma kzero_union_ok : forall E M b1 o1 n1 b2 o2 n2,
  kentry_ok SEGS E M (KZero (SA b1 o1) n1) -> kentry_ok SEGS E M (KZero (SA b2 o2) n2) ->
  eaddz (eadd b1 n1) o1 = eaddz b2 o2 ->
  0 <= estart E (SA b1 o1) -> estart E (SA b1 o1) + bv_unsigned (edenot E (eadd n1 n2)) <= 2 ^ 64 ->
  kentry_ok SEGS E M (KZero (SA b1 o1) (eadd n1 n2)).
Proof using .
  intros E M b1 o1 n1 b2 o2 n2 F1 F2 Heq U0 U1.
  cbn [kentry_ok] in F1, F2. destruct F1 as [FL1 Z1]. destruct F2 as [FL2 Z2].
  unfold flat in FL1, FL2.
  assert (EL : bv_unsigned (edenot E (eadd n1 n2)) = (bv_unsigned (edenot E n1) + bv_unsigned (edenot E n2)) mod 2 ^ 64).
  { unfold eadd. rewrite mkAlu_denot. cbn [edenot]. rewrite u_add64. reflexivity. }
  assert (EADJ : (estart E (SA b1 o1) + bv_unsigned (edenot E n1)) mod 2 ^ 64 = estart E (SA b2 o2) mod 2 ^ 64).
  { pose proof (f_equal (fun e => bv_unsigned (edenot E e)) Heq) as Q. cbv beta in Q.
    unfold eaddz, eadd in Q. rewrite !mkAlu_denot in Q. cbn [edenot] in Q. rewrite !u_add64, !u_lit64 in Q.
    unfold estart. cbn [a_base a_off]. unfold two64 in Q.
    rewrite Zplus_mod_idemp_l in Q. rewrite Zplus_mod_idemp_r in Q. rewrite Zplus_mod_idemp_r in Q.
    replace (bv_unsigned (edenot E b1) + o1 + bv_unsigned (edenot E n1)) with (bv_unsigned (edenot E b1) + bv_unsigned (edenot E n1) + o1) by lia. exact Q. }
  pose proof (u64_range (edenot E n1)) as RN1. pose proof (u64_range (edenot E n2)) as RN2.
  assert (HLle : bv_unsigned (edenot E (eadd n1 n2)) <= bv_unsigned (edenot E n1) + bv_unsigned (edenot E n2)).
  { rewrite EL. apply Z.mod_le; lia. }
  pose proof (u64_range (edenot E (eadd n1 n2))) as RNU.
  unfold elenZ in *.
  cbn [kentry_ok]. split.
  - unfold flat. unfold elenZ. lia.
  - unfold elenZ. intros i Hi.
    destruct (Z.lt_ge_cases i (bv_unsigned (edenot E n1))) as [In1|In2].
    + apply Z1. lia.
    + assert (NW : estart E (SA b1 o1) + bv_unsigned (edenot E n1) < 2 ^ 64) by lia.
      assert (ES : estart E (SA b1 o1) + bv_unsigned (edenot E n1) = estart E (SA b2 o2)).
      { rewrite (Z.mod_small (estart E (SA b1 o1) + bv_unsigned (edenot E n1))) in EADJ by lia.
        rewrite (Z.mod_small (estart E (SA b2 o2))) in EADJ by lia. exact EADJ. }
      replace (estart E (SA b1 o1) + i) with (estart E (SA b2 o2) + (i - bv_unsigned (edenot E n1))) by lia.
      apply Z2. lia.
Qed.

Lemma find_kzero_at_sound : forall k e b2 o2 n2, find_kzero_at k e = Some (b2, o2, n2) -> In (KZero (SA b2 o2) n2) k /\ e = eaddz b2 o2.
Proof using .
  intros k e b2 o2 n2. induction k as [|K rest IH]; intros H; [discriminate|]. cbn [find_kzero_at] in H.
  destruct K as [| [b' o'] n'| | | | | | | |]; try (destruct (IH H) as [Hin He]; split; [right; exact Hin | exact He]).
  destruct (expr_eqb e (eaddz b' o')) eqn:Hq.
  - injection H as <- <- <-. apply expr_eqb_eq in Hq. split; [left; reflexivity | exact Hq].
  - destruct (IH H) as [Hin He]. split; [right; exact Hin | exact He].
Qed.

Lemma kzero_join_second_ok : forall E M M' k sf,
  know_ok SEGS E M k -> know_ok SEGS E M' sf -> know_ok SEGS E M' (kimg_clip A k) -> know_ok SEGS E M' (kzero_join_second k sf).
Proof using .
  intros E M M' k sf HK HSF HKC. unfold kzero_join_second.
  destruct sf as [|F0 rest]; [constructor|].
  destruct rest as [|F rest]; [constructor|].
  destruct F as [| [b1 o1] n1| | | | | | | |]; try constructor.
  destruct (find_kzero_at k (eaddz (eadd b1 n1) o1)) as [[[b2 o2] n2]|] eqn:Hf; [|constructor].
  destruct (flat_x k b1 o1 (eadd n1 n2)) eqn:Hfl; [|constructor].
  destruct (find_kzero_at_sound k _ b2 o2 n2 Hf) as [Hin Heq].
  destruct (flat_x_sound E M k b1 o1 (eadd n1 n2) HK Hfl) as (U0 & U1 & U2).
  assert (Hin' : In (KZero (SA b2 o2) n2) (kimg_clip A k)) by (unfold kimg_clip; apply filter_In; split; [exact Hin | reflexivity]).
  constructor; [|constructor].
  apply (kzero_union_ok E M' b1 o1 n1 b2 o2 n2); [exact (proj1 (Forall_forall _ _) HSF _ (or_intror (or_introl eq_refl))) | exact (proj1 (Forall_forall _ _) HKC _ Hin') | exact Heq | exact U0 | exact U1].
Qed.

Lemma lin_brange_each_val : forall E M kn e lo hi, know_ok SEGS E M kn -> lin_brange_each kn e = Some (lo, hi) ->
  bv_unsigned (edenot E e) = fst (lin_of e) + tden E (snd (lin_of e)).
Proof using .
  intros E M kn e lo hi HK H. unfold lin_brange_each in H.
  pose proof (sum_facts_sound SEGS E M kn kn HK HK) as Hfs.
  destruct (meet_each kn (fst (lin_of e)) (snd (lin_of e)) (sum_facts kn kn)
              (lin_brange_raw kn (sum_facts kn kn) (fst (lin_of e)) (snd (lin_of e)))) as [[l h]|] eqn:Hm; [|discriminate].
  destruct (Z.leb 0 l && Z.ltb h two64)%bool eqn:Hc; [|discriminate].
  apply andb_prop in Hc as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. unfold two64 in H2.
  pose proof (meet_each_sound E M kn _ _ HK _ _ Hfs (fun lo hi Ha => lin_brange_raw_sound E M kn _ _ _ lo hi HK Hfs Ha) l h Hm) as Hb.
  pose proof (lin_of_sound E e) as [q Hq]. unfold lden, AX2S.uE in Hq.
  pose proof (u64_range (edenot E e)). nia.
Qed.

Lemma slice_srl3_denot : forall E M k n, know_ok SEGS E M k ->
  bv_unsigned (edenot E (slice_srl3 k n)) = bv_unsigned (edenot E n) / 8.
Proof using .
  intros E M k n HK. unfold slice_srl3.
  destruct (coeffs_div 8 (snd (lin_of n)) && match lin_brange_each k n with Some _ => true | None => false end)%bool eqn:Hc.
  - apply andb_prop in Hc as [Hdiv Hlb].
    destruct (lin_brange_each k n) as [[lo hi]|] eqn:Hl; [|discriminate].
    pose proof (lin_brange_each_val E M k n lo hi HK Hl) as Hval.
    rewrite (ldiv_terms_sound E 8 _ ltac:(lia) Hdiv) in Hval.
    set (c := fst (lin_of n)) in *. set (T := tden E (ldiv_terms 8 (snd (lin_of n)))) in *.
    pose proof (unlin_sound E (c / 8, ldiv_terms 8 (snd (lin_of n)))) as [q Hq]. unfold lden, AX2S.uE in Hq. cbn [fst snd] in Hq.
    fold T in Hq.
    pose proof (u64_range (edenot E n)) as Rn.
    pose proof (u64_range (edenot E (unlin (c / 8, ldiv_terms 8 (snd (lin_of n)))))) as Ru.
    rewrite Hval. replace (c + 8 * T) with (T * 8 + c) by lia. rewrite Z.div_add_l by lia.
    assert (D : 0 <= T + c / 8 < 2 ^ 61).
    { rewrite Hval in Rn. pose proof (Z.div_mod c 8 ltac:(lia)) as Dc. pose proof (Z.mod_pos_bound c 8 ltac:(lia)). lia. }
    nia.
  - rewrite (mkSrl_denot SEGS E _ k n 3 (Z_to_bv 64 3) HK) by (rewrite u64_lit by lia; reflexivity).
    rewrite u_srl64. rewrite u64_lit by lia. reflexivity.
Qed.

Lemma visslice_sound : forall E cs b n cs2 R FULL model,
  vis_slice A LIMIT cs b n = Some cs2 ->
  cs_ok E cs R FULL model ->
  cs_ok E cs2 R FULL model /\ pc cs2 = pc cs.
Proof using HS HULL_ok KC SEGS_in_hull SHADOW_ok XB XE XN argH_high.
  intros E cs b n cs2 R FULL model Hv HC.
  unfold vis_slice in Hv.
  destruct (split_lit b) as [bb bk] eqn:Hsplit.
  destruct (shadow_of A (kn cs) b n) as [[sb sk] sn0] eqn:Hsh.
  cbv zeta in Hv.
  destruct (xhi_each (kn cs) n) as [nhi|] eqn:Hnhi; [|discriminate].
  match type of Hv with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
  injection Hv as <-.
  apply andb_prop in Hc as [Hc Hbudget]. apply andb_prop in Hc as [Hc Hapg]. apply andb_prop in Hc as [Hc Hapart]. apply andb_prop in Hc as [Hc Hvn].
  apply andb_prop in Hc as [Hc Hvb]. apply andb_prop in Hc as [Hc Hflat]. apply andb_prop in Hc as [Hc Heqb]. apply andb_prop in Hc as [Hc H4096].
  apply andb_prop in Hc as [Halb Haln]. apply Z.ltb_lt in H4096. apply Z.leb_le in Halb. apply expr_eqb_eq in Heqb.
  apply Z.leb_le in Hbudget.
  pose proof (co_know _ _ _ _ _ HC) as HK.
  pose proof (xhi_each_sound E _ (kn cs) n nhi HK Hnhi) as Hnhi'.
  destruct (flat_x_sound E _ (kn cs) bb bk (eaddz n 8) HK Hflat) as (Fb1 & Fb2x & _).
  pose proof (xhi_each_sound E _ (kn cs) n nhi HK Hnhi) as Nhx.

  assert (Lb : 0 <= (nhi + 7) / 8 <= 513).
  { pose proof (u64_range (edenot E n)). split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; lia]. }
  assert (EL : elenZ E (ELit ((nhi + 7) / 8)) = (nhi + 7) / 8).
  { unfold elenZ. cbn [edenot]. rewrite u64_lit by lia. reflexivity. }
  assert (Lsn : bv_unsigned (edenot E n) / 8 <= (nhi + 7) / 8).
  { pose proof (Z.div_le_mono (bv_unsigned (edenot E n)) nhi 8 ltac:(lia) Nhx).
    pose proof (Z.div_le_mono nhi (nhi + 7) 8 ltac:(lia) ltac:(lia)). lia. }
  assert (Fb2 : estart E (SA bb bk) + bv_unsigned (edenot E n) + 8 <= 2 ^ 64).
  { unfold eaddz in Fb2x. rewrite mkAlu_denot in Fb2x. cbn [edenot] in Fb2x. rewrite u_add64, u_lit64 in Fb2x.
    pose proof (u64_range (edenot E n)) as Rn'. unfold two64 in Fb2x. rewrite Zplus_mod_idemp_r in Fb2x.
    rewrite Z.mod_small in Fb2x by lia. lia. }
  assert (Fb3 : 0 <= bv_unsigned (edenot E n)) by (pose proof (u64_range (edenot E n)); lia).
  pose proof (u_of_split E b bb bk Hsplit ltac:(lia)) as Ub.

  assert (Hend : bv_unsigned (edenot E b) + bv_unsigned (edenot E n) = alloc_top (m_vmmaps model)).
  { pose proof (band_alloc_top E cs R FULL model HC) as BT. rewrite <- Heqb in BT. unfold uE in BT. unfold eadd in BT.
    rewrite mkAlu_denot in BT. cbn [edenot] in BT. rewrite u_add64 in BT.
    pose proof (alloc_top_lt64 (m_vmmaps model)) as ATL. pose proof (u64_range (edenot E b)) as Rb0. pose proof (u64_range (edenot E n)) as Rn0.
    assert (ATP : 0 < alloc_top (m_vmmaps model)).
    { destruct (cs_isp E cs R FULL model HC) as [_ [Hlo _]]. unfold alloc_top, stack_max_size, sp_window_lo in *. lia. }
    try (unfold two64 in BT).
    destruct (Z.lt_ge_cases (bv_unsigned (edenot E b) + bv_unsigned (edenot E n)) (2 ^ 64)) as [L|L].
    - rewrite Z.mod_small in BT by lia. exact BT.
    - assert (Hm : (bv_unsigned (edenot E b) + bv_unsigned (edenot E n)) mod 2 ^ 64 = bv_unsigned (edenot E b) + bv_unsigned (edenot E n) - 2 ^ 64).
      { symmetry. apply (Z.mod_unique _ _ 1); lia. }
      rewrite Hm in BT. rewrite Ub in *. lia. }
  assert (Hbal : bv_unsigned (edenot E b) mod 4096 = 0).
  { destruct (ealign_sound SEGS E _ (kn cs) b HK) as [EA ED].
    assert (D12 : (2 ^ 12 | 2 ^ ealign (kn cs) b)) by (exists (2 ^ (ealign (kn cs) b - 12)); rewrite <- Z.pow_add_r by lia; f_equal; lia).
    destruct (Z.divide_trans _ _ _ D12 ED) as [q Hq]. rewrite Hq. change (2 ^ 12) with 4096. apply Z.mod_mul. lia. }
  set (cs2 := ACS _ _ _ _ _ _ _ _ _ _ _).

  assert (SUB : forall a, hid E cs2 model a = true -> hid E cs model a = true).
  { intros a. apply hid_cons_sub. }

  assert (HA : allowA E cs2 = allow1 E (b, n) ++ allowA E cs) by reflexivity.
  assert (Hcost : A_bytes (allow1 E (b, n)) <= vis_cost nhi).
  { unfold allow1, vis_cost. cbn [A_bytes fst snd]. unfold sh_lo, sh_hi. cbn [fst snd].
    pose proof (u64_range (edenot E b)) as Rb. pose proof (u64_range (edenot E n)) as Rn. unfold uE in *.
    pose proof (pageup_pagedown_gap (bv_unsigned (edenot E b)) (bv_unsigned (edenot E b) + bv_unsigned (edenot E n)) ltac:(lia)) as G1.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    pose proof (pageup_pagedown_gap (shadow_off A + bv_unsigned (edenot E b) / 8)
                  (shadow_off A + (bv_unsigned (edenot E b) + bv_unsigned (edenot E n)) / 8) ltac:(lia)) as G2.
    assert (G3 : (bv_unsigned (edenot E b) + bv_unsigned (edenot E n)) / 8 - bv_unsigned (edenot E b) / 8 <= nhi / 8 + 1) by lia.
    lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }

  assert (HKsh : know_ok SEGS E (Mr E cs2 model FULL) (shadow_facts_at (kn cs) (a_maps cs) sb sk (slice_srl3 (kn cs) n))).
  { unfold shadow_facts_at.
    destruct (find_containing_sh (kn cs) (a_maps cs) [KRWLAZY] sb sk (slice_srl3 (kn cs) n)) as [m|] eqn:Hf; [|constructor].
    unfold find_containing_sh in Hf. apply find_some in Hf as [Hmin Hmb]. apply andb_prop in Hmb as [Hkind Hins].
    apply andb_prop in Hkind as [Hnf Hkind]. apply negb_true_iff in Hnf.
    cbn [existsb] in Hkind. rewrite orb_false_r in Hkind. apply mkind_eqb_eq in Hkind.
    pose proof (xinside_sh_sound E _ (kn cs) sb sk (slice_srl3 (kn cs) n) (am_base m) 0 (am_len m) HK Hins) as [I1 I2].

    assert (Hmv : In (amap_den E m) (vm_maps (m_vmmaps model))) by (eapply maps_match_In; [exact (co_maps _ _ _ _ _ HC) | exact Hmin | exact Hnf]).
    pose proof (proj1 (Forall_forall _ _) (co_bounds _ _ _ _ _ HC) _ Hmv) as (B1 & B2 & B3 & B4 & B5 & B6). cbn [amap_den fst snd] in B1, B2, B3, B4, B5, B6.
    pose proof (alloc_top_lt64 (m_vmmaps model)) as ATL.
    unfold estart in I1, I2. cbn [a_base a_off] in I1, I2. rewrite Z.add_0_r in I1, I2.
    pose proof (u64_range (edenot E (am_base m))) as Rmb.

    unfold shadow_of in Hsh.
    destruct (split_lit (eadd (mkSrl (kn cs) b 3) (ELit (shadow_off A)))) as [sb' sk'] eqn:Hss. injection Hsh as -> -> _.
    assert (Usn : elenZ E (slice_srl3 (kn cs) n) = bv_unsigned (edenot E n) / 8).
    { unfold elenZ. exact (slice_srl3_denot E _ (kn cs) n HK). }
    unfold elenZ in I2. pose proof (u64_range (edenot E (slice_srl3 (kn cs) n))) as Rsn.
    pose proof SHADOW_ok as SO. unfold shadow_ok in SO. pose proof (u64_range (edenot E b)) as Rb.
    set (S0 := estart E (SA sb sk)) in *.
    assert (ES0 : S0 = bv_unsigned (edenot E sb) + sk) by reflexivity.
    assert (HS0 : S0 = shadow_off A + bv_unsigned (edenot E b) / 8).
    { pose proof (split_lit_denot E _ sb sk Hss) as D. unfold eadd in D. rewrite mkAlu_denot in D. cbn [edenot] in D.
      apply (f_equal bv_unsigned) in D. rewrite u_add64 in D.
      rewrite (mkSrl_denot SEGS E _ (kn cs) b 3 (Z_to_bv 64 3) HK) in D by (rewrite u64_lit by lia; reflexivity).
      rewrite u_srl64 in D.
      unfold S0, estart in *. cbn [a_base a_off] in *.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
      rewrite !u64_lit in D by (unfold CEIL in *; lia).
      change (2 ^ (3 mod 64)) with 8 in D.
      rewrite (Z.mod_small (bv_unsigned (edenot E b) / 8 + shadow_off A)) in D by (unfold CEIL, KHI in *; lia).
      lia.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }

    assert (BYTE : forall i, 0 <= i < elenZ E (slice_srl3 (kn cs) n) ->
              Mr E cs2 model FULL (Z_to_bv 64 (S0 + i)) = Some (Z_to_bv 8 0)).
    { intros i Hi. rewrite Usn in Hi.
      set (z := S0 + i).
      assert (Hz : 0 <= z < 2 ^ 64).
      { unfold z. rewrite ES0. pose proof Usn as U2. unfold elenZ in U2. clear - Hi I1 I2 B6 ATL Rsn Rmb Rb U2.
        Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
        lia.
        Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
      assert (Zin : bv_unsigned (edenot E (am_base m)) <= z < bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m))
                    /\ z < alloc_top (m_vmmaps model) /\ (z < img_lo A \/ img_hi A <= z) /\ S0 <= z < S0 + bv_unsigned (edenot E n) / 8).
      { unfold z. rewrite ES0. pose proof Usn as U2. unfold elenZ in U2. clear - Hi I1 I2 B5 B6 Rsn Rmb Rb U2.
        Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
        lia.
        Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
      clearbody z. destruct Zin as (Z1 & Z2 & Z3 & Z4).
      set (a := Z_to_bv 64 z). assert (Ua : bv_unsigned a = z) by (unfold a; apply u64_lit; exact Hz).
      assert (Hm1 : in_ivs (bv_unsigned a) (vm_maps (m_vmmaps model)) = true).
      { eapply in_ivs_maps_match; [exact (co_maps _ _ _ _ _ HC) | exact Hmin | exact Hnf |]. rewrite Ua. exact Z1. }
      destruct (proj1 (Forall_forall _ _) (co_kinds _ _ _ _ _ HC) m Hmin Hkind a ltac:(rewrite Ua; exact Z1)) as [Hna Hlz].
      assert (Hargh : argH E a = false).
      { destruct (argH E a) eqn:Ha; [|reflexivity]. pose proof (co_argh _ _ _ _ _ HC a Ha). lia. }
      assert (Hvis2 : hid E cs2 model a = false).
      { unfold hid. rewrite Hargh. cbn [orb]. apply negb_false_iff. unfold vis.
        rewrite Hm1, Hna, Hlz. cbn [negb andb].
        assert (Hsh2 : in_sh E cs2 (bv_unsigned a) = true).
        { unfold in_sh. cbn [cs2 a_vis existsb]. unfold sh_lo, sh_hi. cbn [fst snd]. unfold uE.
          rewrite Ua. apply orb_true_iff. left. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt].
          - lia.
          - Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
            Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
        unfold in_allow. rewrite Hsh2. rewrite !orb_true_r. reflexivity. }
      assert (Hhid1 : hid E cs model a = true).
      { unfold hid. rewrite Hargh. cbn [orb]. apply negb_true_iff. unfold vis.
        rewrite Hm1, Hna, Hlz. cbn [negb andb].
        assert (Hh : in_hull A (bv_unsigned a) = false).
        { unfold in_hull. rewrite Ua. apply andb_false_iff. destruct Z3; [left; apply Z.leb_gt | right; apply Z.ltb_ge]; lia. }
        assert (Hc : (alloc_top (m_vmmaps model) <=? bv_unsigned a) = false) by (apply Z.leb_gt; rewrite Ua; lia).
        rewrite Hh, Hc. cbn [orb].

        assert (Hold : in_allow E cs (bv_unsigned a) = false).
        { unfold in_allow. apply orb_false_iff.
          assert (P : forall p, In p (a_vis cs) ->
                    ((uE E (fst p) <=? bv_unsigned a) && (bv_unsigned a <? uE E (fst p) + uE E (snd p)))%bool = false
                    /\ ((sh_lo E p <=? bv_unsigned a) && (bv_unsigned a <? sh_hi E p))%bool = false).
          { intros p Hp. pose proof (proj1 (forallb_forall _ _) Hapart p Hp) as Hpp. cbv beta in Hpp.
            destruct (split_lit (fst p)) as [pb pk] eqn:Hps.
            apply andb_prop in Hpp as [Hpp Hap1x]. apply andb_prop in Hpp as [Hpf Hap2].
            destruct (flat_x_sound E _ (kn cs) pb pk (snd p) HK Hpf) as (Fp1 & Fp2 & Fp3).
            pose proof (u_of_split E (fst p) pb pk Hps ltac:(lia)) as Up.
            assert (A1 : estart E (SA bb bk) + elenZ E n <= estart E (SA pb pk) \/ estart E (SA pb pk) + elenZ E (snd p) <= estart E (SA bb bk)).
            { apply orb_prop in Hap1x as [Hap1x|Hin].
              2: {
                right. unfold inside_tracked in Hin. rewrite Hps in Hin. apply existsb_exists in Hin as (mm & Hmmin & Hmmb).
                apply andb_prop in Hmmb as [Hnf' Hinsd]. apply negb_true_iff in Hnf'.
                destruct (xinside_sound SEGS E _ (kn cs) pb pk (snd p) (am_base mm) 0 (am_len mm) HK Hinsd) as [J1 J2].
                assert (Hmmv : In (amap_den E mm) (vm_maps (m_vmmaps model))) by (eapply maps_match_In; [exact (co_maps _ _ _ _ _ HC) | exact Hmmin | exact Hnf']).
                pose proof (proj1 (Forall_forall _ _) (co_bounds _ _ _ _ _ HC) _ Hmmv) as (C1 & C2 & C3 & C4 & C5 & C6).
                cbn [amap_den fst snd] in C1, C2, C3, C4, C5, C6.
                unfold estart in J2 at 2. unfold elenZ in J2. cbn [a_base a_off] in J2. rewrite Z.add_0_r in J2.
                unfold elenZ. rewrite <- Ub.
                set (X := bv_unsigned (edenot E (am_base mm)) + bv_unsigned (edenot E (am_len mm))) in *.
                assert (HX : X mod 4096 = 0) by (unfold X; rewrite Z.add_mod by lia; rewrite C2, C3; reflexivity).
                pose proof (Z.div_mod X 4096 ltac:(lia)) as DX. pose proof (Z.div_mod (bv_unsigned (edenot E b)) 4096 ltac:(lia)) as DB.
                rewrite HX in DX. rewrite Hbal in DB. nia. }
              apply orb_prop in Hap1x as [Hap1|Hme]; [exact (ranges_apart_x_sound SEGS E _ (kn cs) _ _ _ _ _ _ HK Hap1)|].
              right. unfold is_map_entry in Hme. apply existsb_exists in Hme as (mm & Hmmin & Hmmb).
              apply andb_prop in Hmmb as [Hmmb Hlen]. apply andb_prop in Hmmb as [Hnf' Hbase]. apply negb_true_iff in Hnf'.
              apply expr_eqb_eq in Hbase. apply expr_eqb_eq in Hlen.
              assert (Hmmv : In (amap_den E mm) (vm_maps (m_vmmaps model))) by (eapply maps_match_In; [exact (co_maps _ _ _ _ _ HC) | exact Hmmin | exact Hnf']).
              pose proof (proj1 (Forall_forall _ _) (co_bounds _ _ _ _ _ HC) _ Hmmv) as (C1 & C2 & C3 & C4 & C5 & C6).
              cbn [amap_den fst snd] in C1, C2, C3, C4, C5, C6. rewrite Hbase in C2, C4, C5, C6. rewrite Hlen in C1, C3, C5, C6.
              pose proof (xhi_each_sound E _ (kn cs) n nhi HK Hnhi) as Nh.
              unfold elenZ. rewrite <- Up, <- Ub.
              set (X := bv_unsigned (edenot E (fst p)) + bv_unsigned (edenot E (snd p))) in *.
              assert (HX : X mod 4096 = 0) by (unfold X; rewrite Z.add_mod by lia; rewrite C2, C3; reflexivity).
              pose proof (Z.div_mod X 4096 ltac:(lia)) as DX. pose proof (Z.div_mod (bv_unsigned (edenot E b)) 4096 ltac:(lia)) as DB.
              rewrite HX in DX. rewrite Hbal in DB. nia. }
            pose proof (ranges_apart_x_sound SEGS E _ (kn cs) _ _ _ _ _ _ HK Hap2) as A2.
            fold S0 in A2. rewrite EL in A2. unfold elenZ in A1, A2. rewrite Usn in A2 |- * || idtac.
            change (elenZ E (slice_srl3 (kn cs) n)) with (bv_unsigned (edenot E (slice_srl3 (kn cs) n))) in Hi |- * || idtac.
            unfold sh_lo, sh_hi, uE. rewrite Up, Ua. rewrite <- Ub in A1.
            Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
            pose proof Usn as U'. unfold elenZ in U'. rewrite ?U' in A2.
            split; apply andb_false_iff.
            - destruct A2 as [A2|A2]; [left; apply Z.leb_gt | right; apply Z.ltb_ge]; lia.
            - destruct A1 as [A1|A1]; [left; apply Z.leb_gt | right; apply Z.ltb_ge]; lia.
            Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
          unfold in_vis, in_sh. split; apply existsb_false_forall; intros p Hp; [exact (proj1 (P p Hp)) | exact (proj2 (P p Hp))]. }
        rewrite Hold. reflexivity. }
      assert (Hsw : in_sw (bv_unsigned a) = true).
      { unfold in_sw. rewrite Ua. pose proof (alloc_top_cs E cs R FULL model HC) as AT.
        unfold sw_off_ok in Hapg. apply andb_prop in Hapg as [W1 W2]. apply Z.leb_le in W1. apply Z.leb_le in W2.
        unfold SW_LO, KHI, ATOPMAX, CEIL in *.
        Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
        apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
        Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
      unfold Mr, mrestrict. rewrite Hvis2.
      apply (co_zero _ _ _ _ _ HC a Hhid1 Hm1 Hna Hlz (or_intror Hsw)). }
    assert (Hfl : flat E (SA sb sk) (elenZ E (slice_srl3 (kn cs) n))).
    { unfold flat. fold S0. rewrite Usn. unfold CEIL in *.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
    constructor; [|constructor; [|constructor]].
    -   cbn [kentry_ok]. split; [exact Hfl|]. intros d w Hd Hdw.
      pose proof Hfl as (F1 & F2 & F3 & F4). fold S0 in F1, F2, F3, F4. fold S0.
      assert (ES1 : S0 = estart E (SA sb sk)) by reflexivity.
      destruct w as [|w']; [reflexivity|].
      apply store_ok_of_all; [rewrite u64_lit by lia; lia|].
      intros x Hx. rewrite u64_lit in Hx by lia.
      unfold wview. replace x with (Z_to_bv 64 (S0 + (bv_unsigned x - S0))) by (apply bv_eq; rewrite u64_lit; pose proof (u64_range x); lia).
      rewrite (BYTE (bv_unsigned x - S0)) by lia. discriminate.
    -   cbn [kentry_ok]. split; [exact Hfl|]. intros i Hi. fold S0. apply BYTE. exact Hi. }
  assert (HKk : know_ok SEGS E (Mr E cs2 model FULL) (kimg_clip A (kn cs))).
  { unfold Mr. eapply know_ok_unhide; [apply H_off_segments_cs | apply kimg_clip_in_hull | exact SUB | | ].
    - intros a Ha. apply hid_hull. exact Ha.
    - apply know_ok_filter. exact HK. }
  split; [|reflexivity].
  destruct HC. constructor; cbn [cs2 a_ss a_maps a_totsz a_ylo a_eager a_vis a_abytes a_brk a_fd a_tidset kn mk_ss s_regs s_log s_know];
    try assumption; try reflexivity.
  -
    apply Forall_app. split; [|apply Forall_app; split; [|apply Forall_app; split; [exact HKsh | exact HKk]]].
    + exact (kwr_join_first_ok E _ _ (kn cs) _ HK HKsh HKk).
    + exact (kzero_join_second_ok E _ _ (kn cs) _ HK HKsh HKk).
  -   rewrite HA, A_bytes_app. lia.
  -   rewrite HA. apply MInv_app; [exact co_minv0|]. rewrite A_bytes_app. pose proof co_limit0. lia.
  -   intros a Ha. apply co_zero0. apply SUB. exact Ha.
Qed.

Definition ext1 (E : env) (v : nat) (a : word) : env :=
  Env (fun n => if Nat.eqb n v then a else ev E n) (eb E).

Lemma ext1_agree : forall E v a, env_agree v E (ext1 E v a).
Proof using .
  intros E v a. split; [|reflexivity]. intros n Hn. cbn [ext1 ev].
  destruct (Nat.eqb_spec n v); [lia | reflexivity].
Qed.
Lemma ext1_at : forall E v a, ev (ext1 E v a) v = a.
Proof using . intros. cbn [ext1 ev]. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma env_agree_le : forall b b' E E', env_agree b' E E' -> (b <= b')%nat -> env_agree b E E'.
Proof using . intros b b' E E' [H1 H2] Hle. split; [|exact H2]. intros n Hn. apply H1. lia. Qed.
Lemma env_agree_refl : forall b E, env_agree b E E.
Proof using . intros. split; [intros; reflexivity | reflexivity]. Qed.
Lemma env_agree_trans : forall b E1 E2 E3, env_agree b E1 E2 -> env_agree b E2 E3 -> env_agree b E1 E3.
Proof using . intros b E1 E2 E3 [A1 B1] [A2 B2]. split; [intros n Hn; rewrite A1 by lia; apply A2; lia | congruence]. Qed.
Lemma env_agree_sym : forall b E1 E2, env_agree b E1 E2 -> env_agree b E2 E1.
Proof using . intros b E1 E2 [A1 B1]. split; [intros n Hn; symmetry; apply A1; lia | congruence]. Qed.

Lemma expr_vars_lt_eq : forall b e, AP.expr_vars_lt b e = AxSymRun3.expr_vars_lt b e.
Proof using . intros b e. induction e; cbn; try rewrite IHe1, IHe2; try rewrite IHe; reflexivity. Qed.
Lemma kentry_vars_lt_eq : forall b K, AP.kentry_vars_lt b K = AxSymRun3.kentry_vars_lt b K.
Proof using .
  intros b K. destruct K as [[? ?] | [? ?] | [? ?] | | | | [? ?] | [? ?] ? [? ?] ?| [? ?] ? ?| [? ?] ?];
    cbn -[AP.expr_vars_lt AxSymRun3.expr_vars_lt]; unfold AP.saddr_vars_lt, AxSymRun3.saddr_vars_lt; cbn [a_base];
    rewrite ?expr_vars_lt_eq; reflexivity.
Qed.
Lemma kn_vars_lt_eq : forall b k, AP.kn_vars_lt b k = AxSymRun3.kn_vars_lt b k.
Proof using . intros b k. induction k; cbn [AP.kn_vars_lt AxSymRun3.kn_vars_lt]; [reflexivity|]. rewrite kentry_vars_lt_eq, IHk. reflexivity. Qed.
Lemma sr_vars_lt_eq : forall b sr, AP.sr_vars_lt b sr = AxSymRun3.sr_vars_lt b sr.
Proof using . intros b sr. induction sr; cbn [AP.sr_vars_lt AxSymRun3.sr_vars_lt]; [reflexivity|]. rewrite expr_vars_lt_eq, IHsr. reflexivity. Qed.

Lemma edenot_agree' : forall b E E' e, env_agree b E E' -> AP.expr_vars_lt b e = true -> edenot E e = edenot E' e.
Proof. intros. eapply edenot_agree; [eassumption | rewrite <- expr_vars_lt_eq; assumption]. Qed.
Lemma know_ok_agree' : forall b E E' M k, env_agree b E E' -> AP.kn_vars_lt b k = true -> know_ok SEGS E M k -> know_ok SEGS E' M k.
Proof. intros. eapply know_ok_agree; [eassumption | rewrite <- kn_vars_lt_eq; eassumption | assumption]. Qed.
Lemma regs_ok_agree' : forall b E E' sr R, env_agree b E E' -> AP.sr_vars_lt b sr = true -> regs_ok E sr R -> regs_ok E' sr R.
Proof. intros. eapply regs_ok_agree; [eassumption | rewrite <- sr_vars_lt_eq; eassumption | assumption]. Qed.

Lemma sd_agree : forall D E E' fs s,
  env_agree nx0 E E' -> shape_vars_lt nx0 s = true -> sd D E fs s = sd D E' fs s.
Proof using HOLES_agree.
  intros D E E' fs s Hag. induction s; cbn [shape_vars_lt sd]; intros H; try reflexivity.
  - rewrite IHs by exact H. unfold Wp. replace (flat_map (piece_den E') ps) with (flat_map (piece_den E) ps); [reflexivity|].
    apply flat_map_ext. intros [bs|k]; cbn [piece_den]; [reflexivity|]. destruct Hag as [_ Heb]. rewrite Heb. reflexivity.
  - apply andb_prop in H as [H1 H2]. rewrite IHs1, IHs2 by assumption. reflexivity.
  - apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    rewrite IHs1, IHs2 by assumption. rewrite (edenot_agree' nx0 E E' e Hag H1). reflexivity.
  - apply HOLES_agree. exact Hag.
Qed.

Lemma t_exit_has_nil : forall code fs, t_exit code fs [].
Proof using . intros. unfold t_exit. apply t_emit_has_nil. Qed.
Lemma sd_has_nil : forall D E fs s, D [] -> sd D E fs s [].
Proof using HOLES_nil.
  intros D E fs s HD. induction s; cbn [sd].
  - reflexivity.
  - apply t_exit_has_nil.
  - apply t_emit_has_nil.
  - left. exact IHs1.
  - destruct (_ <=? _)%Z; assumption.
  - apply HOLES_nil.
  - exact HD.
Qed.
Lemma t_alt2_nil_l : forall T : TSet, T [] -> t_eq (t_alt2 t_nil T) T.
Proof using . intros T HT tr. unfold t_alt2, t_nil. split; [intros [->|H]; assumption | intros H; right; exact H]. Qed.
Lemma t_alt2_nil_r : forall T : TSet, T [] -> t_eq (t_alt2 T t_nil) T.
Proof using . intros T HT tr. unfold t_alt2, t_nil. split; [intros [H| ->]; assumption | intros H; left; exact H]. Qed.

Lemma t_eq_refl' : forall T : TSet, t_eq T T.
Proof. intros T tr. tauto. Qed.
Lemma listZ_eqb_eq : forall x y, listZ_eqb x y = true -> x = y.
Proof using .
  induction x as [|a x IH]; intros [|b y] H; cbn [listZ_eqb] in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. apply Z.eqb_eq in H1. rewrite (IH y H2), H1. reflexivity.
Qed.
Lemma spieces_eqb_eq : forall x y, spieces_eqb x y = true -> x = y.
Proof using .
  induction x as [|a x IH]; intros [|b y] H; cbn [spieces_eqb] in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. rewrite (IH y H2). f_equal.
  destruct a as [l|k], b as [l'|k']; cbn [spiece_eqb] in H1; try discriminate.
  - apply listZ_eqb_eq in H1. congruence.
  - apply Nat.eqb_eq in H1. congruence.
Qed.
Lemma shape_eqb_eq : forall x y, shape_eqb x y = true -> x = y.
Proof using .
  induction x; intros y H; destruct y; cbn [shape_eqb] in H; try discriminate;
    repeat match type of H with (_ && _)%bool = true => apply andb_prop in H as [H ?X] end; try reflexivity.
  - apply Z.eqb_eq in H. congruence.
  - apply Z.eqb_eq in H. apply spieces_eqb_eq in X0. rewrite (IHx _ X). congruence.
  - rewrite (IHx1 _ H), (IHx2 _ X). reflexivity.
  - apply expr_eqb_eq in H. apply Z.eqb_eq in X1. rewrite (IHx1 _ X0), (IHx2 _ X). congruence.
  - apply Nat.eqb_eq in H. congruence.
Qed.

Lemma sd_salt2 : forall D E fs a b, D [] ->
  t_eq (t_alt2 (sd D E fs a) (sd D E fs b)) (sd D E fs (salt2 a b)).
Proof using HOLES_nil HS XB XE XN nx0.
  intros D E fs a b HD.
  assert (Ha : sd D E fs a []) by (apply sd_has_nil; exact HD).
  assert (Hb : sd D E fs b []) by (apply sd_has_nil; exact HD).
  unfold salt2.
  assert (ABS : forall x y, x = y -> t_eq (t_alt2 (sd D E fs x) (sd D E fs y)) (sd D E fs x)).
  { intros x y <- tr. unfold t_alt2. split; [intros [H|H]; exact H | intros H; left; exact H]. }
  destruct a; destruct b;
    try solve [ cbn [sd] in *; first [apply t_alt2_nil_l; assumption | apply t_alt2_nil_r; assumption] ];
    match goal with |- context [if shape_eqb ?u ?v then _ else _] =>
      destruct (shape_eqb u v) eqn:Hxy; [ apply ABS, shape_eqb_eq, Hxy | apply t_eq_refl' ] end.
Qed.
Lemma salt2_vars : forall b x y, shape_vars_lt b x = true -> shape_vars_lt b y = true -> shape_vars_lt b (salt2 x y) = true.
Proof using .
  intros b x y Hx Hy. unfold salt2.
  destruct x; destruct y; cbn [shape_vars_lt] in *; rewrite ?Hx, ?Hy; try reflexivity; try assumption;
    match goal with |- context [if shape_eqb ?u ?v then _ else _] => destruct (shape_eqb u v); cbn [shape_vars_lt] in *; rewrite ?Hx, ?Hy; try reflexivity; try assumption end.
Qed.

Definition node1_stmt (pre : acs -> bool) (node : acs -> option acs) : Prop :=
  forall cs cs' E R FULL model T,
    cs_ok E cs R FULL model -> pre cs = true -> node cs = Some cs' ->
    (forall E' R' FULL' model',
        env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> cs_ok E' cs' R' FULL' model' -> m_fs model' = m_fs model ->
        srealizes SEGSr (cfg R' (pc cs') FULL' model') T) ->
    srealizes SEGSr (cfg R (pc cs) FULL model) T.

Definition always (cs : acs) : bool := true.

Definition sys_stmt (y : snode) : Prop := node1_stmt (is_ecall_at SEGS) (node_sys A nx0 y).

Definition x_stmt (x : xnode) : Prop := forall args, node1_stmt always (node_x SEGS A nx0 rz x args).

Definition fresh_stmt : Prop := forall r logc base, node1_stmt always (fun cs => node_fresh nx0 cs r logc base).

Definition join_stmt : Prop := forall b off n, node1_stmt always (fun cs => node_join SEGS cs b off n).

Definition brk2_stmt : Prop :=
  forall cs csa csb E R FULL model T,
    cs_ok E cs R FULL model -> is_ecall_at SEGS cs = true -> node_brk2 A LIMIT cs = Some (csa, csb) ->
    (forall E' R' FULL' model',
        env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> cs_ok E' csa R' FULL' model' -> m_fs model' = m_fs model ->
        srealizes SEGSr (cfg R' (pc csa) FULL' model') T) ->
    (forall E' R' FULL' model',
        env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> cs_ok E' csb R' FULL' model' -> m_fs model' = m_fs model ->
        srealizes SEGSr (cfg R' (pc csb) FULL' model') T) ->
    srealizes SEGSr (cfg R (pc cs) FULL model) T.

Definition exit_stmt : Prop :=
  forall cs code E R FULL model,
    cs_ok E cs R FULL model -> is_ecall_at SEGS cs = true -> node_exit cs = Some code ->
    srealizes SEGSr (cfg R (pc cs) FULL model) (t_exit (Z_to_bv 64 code) (m_fs model)).

Definition ext_stmt : Prop := forall id args, node1_stmt always (XN id args).

Definition ext2_stmt : Prop :=
  forall id args cs csa csb E R FULL model TA TB,
    cs_ok E cs R FULL model -> XB id args cs = Some (csa, csb) ->
    (forall E' R' FULL' model',
        env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> cs_ok E' csa R' FULL' model' -> m_fs model' = m_fs model ->
        srealizes SEGSr (cfg R' (pc csa) FULL' model') TA) ->
    (forall E' R' FULL' model',
        env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> cs_ok E' csb R' FULL' model' -> m_fs model' = m_fs model ->
        srealizes SEGSr (cfg R' (pc csb) FULL' model') TB) ->
    srealizes SEGSr (cfg R (pc cs) FULL model) (t_alt2 TA TB).

Definition mm2_stmt (node : acs -> option (acs * acs)) : Prop :=
  forall cs csa csb E R FULL model TB,
    cs_ok E cs R FULL model -> is_ecall_at SEGS cs = true -> node cs = Some (csa, csb) ->
    (forall E' R' FULL' model',
        env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> cs_ok E' csb R' FULL' model' -> m_fs model' = m_fs model ->
        srealizes SEGSr (cfg R' (pc csb) FULL' model') TB) ->
    srealizes SEGSr (cfg R (pc cs) FULL model) TB.

Definition mm3_stmt (node : acs -> option (acs * acs * list acs)) : Prop :=
  forall cs csa csb cscs E R FULL model TB,
    cs_ok E cs R FULL model -> is_ecall_at SEGS cs = true -> node cs = Some (csa, csb, cscs) ->
    (forall E' R' FULL' model',
        env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> cs_ok E' csb R' FULL' model' -> m_fs model' = m_fs model ->
        srealizes SEGSr (cfg R' (pc csb) FULL' model') TB) ->
    srealizes SEGSr (cfg R (pc cs) FULL model) TB.

Definition emit_stmt : Prop :=
  forall id args cs fd ps cs' E R FULL model T,
    cs_ok E cs R FULL model -> XE id args cs = Some (fd, ps, cs') -> T [] ->
    (forall E' R' FULL' model',
        env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> cs_ok E' cs' R' FULL' model' -> m_fs model' = m_fs model ->
        srealizes SEGSr (cfg R' (pc cs') FULL' model') T) ->
    srealizes SEGSr (cfg R (pc cs) FULL model) (t_emit (Wp E fd ps) T).

Definition holes_stmt : Prop :=
  forall h ch, HS h = Some ch ->
  forall E R FULL model, cs_ok E ch R FULL model ->
    srealizes SEGSr (cfg R (pc ch) FULL model) (HOLES (hole_of h) E (m_fs model)).

Definition brk2s_stmt : Prop :=
  forall cs csa csb E R FULL model T,
    cs_ok E cs R FULL model -> is_ecall_at SEGS cs = true -> node_brk2s A LIMIT cs = Some (csa, csb) ->
    (forall E' R' FULL' model',
        env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> cs_ok E' csa R' FULL' model' -> m_fs model' = m_fs model ->
        srealizes SEGSr (cfg R' (pc csa) FULL' model') T) ->
    (forall E' R' FULL' model',
        env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> cs_ok E' csb R' FULL' model' -> m_fs model' = m_fs model ->
        srealizes SEGSr (cfg R' (pc csb) FULL' model') T) ->
    srealizes SEGSr (cfg R (pc cs) FULL model) T.

Hypothesis node_sys_sound : forall y, sys_stmt y.
Hypothesis node_brk2_sound : brk2_stmt.
Hypothesis node_brk2s_sound : brk2s_stmt.
Hypothesis node_mmap2_sound : mm2_stmt (node_mmap2 A nx0 LIMIT).
Hypothesis node_mmapin_sound : forall hole : bool, mm3_stmt (node_mmapin A LIMIT hole).
Hypothesis node_mprotect2_sound : mm2_stmt (node_mprotect2 A LIMIT).
Hypothesis node_exit_sound : exit_stmt.
Hypothesis node_x_sound : forall x, x_stmt x.
Hypothesis node_join_sound : join_stmt.
Hypothesis node_ext_sound : ext_stmt.
Hypothesis node_emit_sound : emit_stmt.
Hypothesis node_ext2_sound : ext2_stmt.
Hypothesis HS_sound : holes_stmt.

Lemma kn_contra_sound : forall E M k, know_ok SEGS E M k -> kn_contra k = true -> False.
Proof using .
  intros E M k HK H. unfold kn_contra in H. apply existsb_exists in H as (K & Hin & HKb).
  pose proof (proj1 (Forall_forall _ _) HK K Hin) as HKK.
  destruct K as [| | | | |e lo hi| | | |]; try discriminate. cbn [kentry_ok] in HKK.
  destruct (Z.ltb hi lo) eqn:Hlt; [apply Z.ltb_lt in Hlt; lia|].
  assert (GEN : forall c ts, lin_of e = (c, ts) ->
            match lin_range (erange k) c ts with
            | Some (a, b) => (Z.leb 0 a && Z.ltb b two64 && (Z.ltb b lo || Z.ltb hi a))%bool
            | None => false end = true -> False).
  { intros c ts Hle Hm.
    destruct (lin_range (erange k) c ts) as [[a b]|] eqn:Hlr; [|discriminate].
    apply andb_prop in Hm as [Hm Hd]. apply andb_prop in Hm as [Ha Hb].
    apply Z.leb_le in Ha. apply Z.ltb_lt in Hb. unfold two64 in Hb.
    pose proof (lin_range_sound E (erange k) (fun a lo hi Ha => erange_sound SEGS E M k a lo hi HK Ha) _ _ _ _ Hlr) as Hbd.
    pose proof (lin_of_sound E e) as [q Hq]. unfold lden, AX2S.uE in Hq. rewrite Hle in Hq. cbn [fst snd] in Hq.
    pose proof (u64_range (edenot E e)).
    assert (q = 0)%Z by nia. subst q.
    apply orb_prop in Hd as [Hd|Hd]; apply Z.ltb_lt in Hd; lia. }
  destruct e; try discriminate;
    (destruct (lin_of _) as [c [|t1 [|t2 ts]]] eqn:Hle; try discriminate; exact (GEN _ _ eq_refl HKb)).
Qed.

Lemma xlo1_sound : forall E M k e lo, know_ok SEGS E M k -> xlo1 k e = Some lo -> lo <= bv_unsigned (edenot E e).
Proof using .
  intros E M k e lo HK H. unfold xlo1 in H.
  assert (LIT : forall z, e = ELit z -> Some (zlit64 z) = Some lo -> lo <= bv_unsigned (edenot E e)).
  { intros z -> Hs. injection Hs as <-. cbn [edenot]. rewrite zlit64_eq, u_lit64. lia. }
  destruct e; [exact (LIT _ eq_refl H)|..]; clear LIT;
  (destruct (erange k _) as [[l1 h1]|] eqn:He; [pose proof (erange_sound SEGS E M k _ l1 h1 HK He)|];
   destruct (lin_brange k _) as [[l2 h2]|] eqn:Hb; [pose proof (lin_brange_sound SEGS E M k _ l2 h2 HK Hb)| |pose proof (lin_brange_sound SEGS E M k _ l2 h2 HK Hb)|];
   [..|   destruct (lin_srange k _) as [[l3 h3]|] eqn:Hs; [pose proof (lin_srange_sound SEGS E M k _ l3 h3 HK Hs)|]];
   try discriminate; injection H as <-; lia).
Qed.

Lemma xhi1_sound : forall E M k e hi, know_ok SEGS E M k -> xhi1 k e = Some hi -> bv_unsigned (edenot E e) <= hi.
Proof using .
  intros E M k e hi HK H. unfold xhi1 in H.
  assert (LIT : forall z, e = ELit z -> Some (zlit64 z) = Some hi -> bv_unsigned (edenot E e) <= hi).
  { intros z -> Hs. injection Hs as <-. cbn [edenot]. rewrite zlit64_eq, u_lit64. lia. }
  destruct e; [exact (LIT _ eq_refl H)|..]; clear LIT;
  (destruct (erange k _) as [[l1 h1]|] eqn:He; [pose proof (erange_sound SEGS E M k _ l1 h1 HK He)|];
   destruct (lin_brange k _) as [[l2 h2]|] eqn:Hb; [pose proof (lin_brange_sound SEGS E M k _ l2 h2 HK Hb)| |pose proof (lin_brange_sound SEGS E M k _ l2 h2 HK Hb)|];
   [..|   destruct (lin_srange k _) as [[l3 h3]|] eqn:Hs; [pose proof (lin_srange_sound SEGS E M k _ l3 h3 HK Hs)|]];
   try discriminate; injection H as <-; lia).
Qed.

Lemma deand_sound : forall E e e' s, deand e = (e', s) ->
  0 <= s /\ exists rho, 0 <= rho <= s /\ bv_unsigned (edenot E e) = (bv_unsigned (edenot E e') - rho) mod 2 ^ 64.
Proof using .
  intros E e. induction e as [z|n|op a IHa b IHb|op a IHa b IHb|op a IHa b IHb|op a IHa b IHb|u w sx a IHa|bk bo bn bw];
    intros e' s Hd;
    try (cbn [deand] in Hd; injection Hd as <- <-; split; [lia|]; exists 0; split; [lia|];
         rewrite Z.sub_0_r, Z.mod_small by (apply u64_range); reflexivity).
  cbn [deand] in Hd. fold (deand a) (deand b) in Hd.
  destruct op;
    try (injection Hd as <- <-; split; [lia|]; exists 0; split; [lia|];
         rewrite Z.sub_0_r, Z.mod_small by (apply u64_range); reflexivity).
  -
    destruct (deand a) as [a' s1] eqn:Ha. destruct (deand b) as [b' s2] eqn:Hb. injection Hd as <- <-.
    destruct (IHa a' s1 eq_refl) as [Hs1 [ra [Hra Ea]]]. destruct (IHb b' s2 eq_refl) as [Hs2 [rb [Hrb Eb]]].
    split; [lia|]. exists (ra + rb). split; [lia|].
    cbn [edenot]. rewrite !u_add64, Ea, Eb. unfold two64.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    pose proof (u64_range (edenot E a')). pose proof (u64_range (edenot E b')).
    set (A1 := bv_unsigned (edenot E a')) in *. set (B1 := bv_unsigned (edenot E b')) in *.
    nia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
  -
    destruct b as [m| | | | | | |];
      try (injection Hd as <- <-; split; [lia|]; exists 0; split; [lia|];
           rewrite Z.sub_0_r, Z.mod_small by (apply u64_range); reflexivity).
    cbv zeta in Hd.
    set (m' := m mod two64) in Hd. set (j := Z.log2 (two64 - m')) in Hd.
    destruct (Z.eqb (two64 - m') (2 ^ j) && Z.leb j 48)%bool eqn:Ht;
      [|injection Hd as <- <-; split; [lia|]; exists 0; split; [lia|];
         rewrite Z.sub_0_r, Z.mod_small by (apply u64_range); reflexivity].
    apply andb_prop in Ht as [Hm Hj]. apply Z.eqb_eq in Hm. apply Z.leb_le in Hj.
    assert (Hj0 : 0 <= j) by (unfold j; apply Z.log2_nonneg).
    destruct (deand a) as [a' s0] eqn:Ha. injection Hd as <- <-.
    destruct (IHa a' s0 eq_refl) as [Hs0 [ra [Hra Ea]]].
    assert (Hp : 0 < 2 ^ j) by (apply Z.pow_pos_nonneg; lia).
    split; [lia|].
    set (X := bv_unsigned (edenot E a)) in *.
    pose proof (u64_range (edenot E a)) as HX. fold X in HX.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    assert (Hr : 0 <= X mod 2 ^ j < 2 ^ j) by (apply Z.mod_pos_bound; lia).
    assert (Hr2 : X mod 2 ^ j <= X) by (apply Z.mod_le; lia).
    exists (ra + X mod 2 ^ j). split; [lia|].
    cbn [edenot]. rewrite u_and64, u_lit64. fold X. fold m'.
    assert (Hm' : 0 <= m' < two64) by (unfold m'; apply Z.mod_pos_bound; unfold two64; lia).
    replace m' with (2 ^ 64 - 2 ^ j) by (unfold two64 in *; lia).
    rewrite land_highmask by lia.
    pose proof (u64_range (edenot E a')) as HA'. set (A' := bv_unsigned (edenot E a')) in *.
    set (r := X mod 2 ^ j) in *. clearbody r.
    rewrite Ea. rewrite Ea in HX. nia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma deand_vars : forall bnd e e' s, deand e = (e', s) -> AP.expr_vars_lt bnd e = true -> AP.expr_vars_lt bnd e' = true.
Proof using .
  intros bnd e. induction e as [z|n|op a IHa b IHb|op a IHa b IHb|op a IHa b IHb|op a IHa b IHb|u w sx a IHa|bk bo bn bw];
    intros e' s Hd Hv; try (cbn [deand] in Hd; injection Hd as <- <-; exact Hv).
  cbn [deand] in Hd. fold (deand a) (deand b) in Hd.
  pose proof Hv as Hv0.
  cbn [AP.expr_vars_lt] in Hv. apply andb_prop in Hv as [Hva Hvb].
  destruct op; try (injection Hd as <- <-; exact Hv0).
  - destruct (deand a) as [a' s1] eqn:Ha. destruct (deand b) as [b' s2] eqn:Hb. injection Hd as <- <-.
    cbn [AP.expr_vars_lt]. rewrite (IHa a' s1 eq_refl Hva), (IHb b' s2 eq_refl Hvb). reflexivity.
  - destruct b as [m| | | | | | |]; try (injection Hd as <- <-; exact Hv0).
    cbv zeta in Hd.
    destruct (Z.eqb _ _ && Z.leb _ 48)%bool; [|injection Hd as <- <-; exact Hv0].
    destruct (deand a) as [a' s0] eqn:Ha. injection Hd as <- <-. exact (IHa a' s0 eq_refl Hva).
Qed.

Lemma xb2_sound : forall E M k e lo hi, know_ok SEGS E M k -> xb2 k e = Some (lo, hi) ->
  lo <= bv_unsigned (edenot E e) <= hi.
Proof using .
  intros E M k e lo hi HK H. unfold xb2 in H.
  set (plain := match xlo1 k e, xhi1 k e with Some lo, Some hi => Some (lo, hi) | _, _ => None end) in H.
  assert (HP : forall lo hi, plain = Some (lo, hi) -> lo <= bv_unsigned (edenot E e) <= hi).
  { intros l h Hp. unfold plain in Hp.
    destruct (xlo1 k e) as [l1|] eqn:H1; [|discriminate]. destruct (xhi1 k e) as [h1|] eqn:H2; [|discriminate].
    injection Hp as <- <-. split; [eapply xlo1_sound; eassumption | eapply xhi1_sound; eassumption]. }
  destruct (deand e) as [e' s] eqn:Hd.
  destruct (deand_sound E e e' s Hd) as [Hs [rho [Hrho Ee]]].
  destruct (Z.eqb s 0); [exact (HP lo hi H)|].
  destruct (xlo1 k e') as [lo'|] eqn:H1; [|exact (HP lo hi H)].
  destruct (xhi1 k e') as [hi'|] eqn:H2; [|exact (HP lo hi H)].
  destruct (Z.leb s lo') eqn:Hsl; [|exact (HP lo hi H)]. apply Z.leb_le in Hsl.
  pose proof (xlo1_sound E M k e' lo' HK H1) as L1. pose proof (xhi1_sound E M k e' hi' HK H2) as L2.
  pose proof (u64_range (edenot E e')) as R'.
  assert (Hue : bv_unsigned (edenot E e) = bv_unsigned (edenot E e') - rho) by (rewrite Ee; apply Z.mod_small; lia).
  destruct plain as [[l0 h0]|].
  - specialize (HP l0 h0 eq_refl). injection H as <- <-. lia.
  - injection H as <- <-. lia.
Qed.

Lemma xlo2_sound : forall E M k e lo, know_ok SEGS E M k -> xlo2 k e = Some lo -> lo <= bv_unsigned (edenot E e).
Proof using .
  intros E M k e lo HK H. unfold xlo2 in H. destruct (xb2 k e) as [[l h]|] eqn:Hb; [|discriminate].
  injection H as <-. exact (proj1 (xb2_sound E M k e l h HK Hb)).
Qed.

Lemma xhi2_sound : forall E M k e hi, know_ok SEGS E M k -> xhi2 k e = Some hi -> bv_unsigned (edenot E e) <= hi.
Proof using .
  intros E M k e hi HK H. unfold xhi2 in H. destruct (xb2 k e) as [[l h]|] eqn:Hb; [|discriminate].
  injection H as <-. exact (proj2 (xb2_sound E M k e l h HK Hb)).
Qed.

Lemma crange_sound : forall E M k e lo hi, know_ok SEGS E M k -> crange k e = Some (lo, hi) ->
  lo <= bv_unsigned (edenot E e) <= hi.
Proof using .
  intros E M k e lo hi HK H. unfold crange in H. destruct (erange k e) as [[l h]|] eqn:Hr.
  - injection H as <- <-. exact (erange_sound SEGS E M k e l h HK Hr).
  - exact (xb2_sound E M k e lo hi HK H).
Qed.

Lemma split_sound_c : forall cs e mid lo hi E R FULL model,
  cs_ok E cs R FULL model -> crange (kn cs) e = Some (lo, hi) ->
  (bv_unsigned (edenot E e) <= mid -> cs_ok E (set_kn cs (KRange e lo mid :: kn cs)) R FULL model)
  /\ (mid < bv_unsigned (edenot E e) -> cs_ok E (set_kn cs (KRange e (mid + 1) hi :: kn cs)) R FULL model).
Proof using .
  intros cs e mid lo hi E R FULL model HC Hr.
  pose proof (crange_sound E _ (kn cs) e lo hi (co_know _ _ _ _ _ HC) Hr) as Hb.
  split; intros Hm; apply cs_ok_set_kn; [exact HC| |exact HC|];
    (constructor; [cbn [kentry_ok]; lia | exact (co_know _ _ _ _ _ HC)]).
Qed.

Lemma residue_fact_sound : forall E E' M M' k e ne,
  know_ok SEGS E M k ->
  edenot E' ne = edenot E e ->
  (forall e' s, deand e = (e', s) -> edenot E' e' = edenot E e') ->
  know_ok SEGS E' M' (residue_fact k e ne).
Proof using .
  intros E E' M M' k e ne HK Hne Hag. unfold residue_fact.
  destruct (deand e) as [e' s] eqn:Hd. destruct (Z.ltb 0 s) eqn:Hs; [|constructor].
  destruct (xlo1 k e') as [lo'|] eqn:H1; [|constructor]. destruct (xhi1 k e') as [hi'|] eqn:H2; [|constructor].
  destruct (Z.leb s lo') eqn:Hsl; [|constructor]. apply Z.leb_le in Hsl.
  constructor; [|constructor]. cbn [kentry_ok]. unfold esub. rewrite mkAlu_denot, u_sub64, Hne, (Hag e' s eq_refl).
  destruct (deand_sound E e e' s Hd) as [Hs0 [rho [Hrho Ee]]].
  pose proof (xlo1_sound E M k e' lo' HK H1) as L1. pose proof (u64_range (edenot E e')) as R'.
  assert (Hue : bv_unsigned (edenot E e) = bv_unsigned (edenot E e') - rho) by (rewrite Ee; apply Z.mod_small; lia).
  rewrite Hue. replace (bv_unsigned (edenot E e') - (bv_unsigned (edenot E e') - rho)) with rho by lia.
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma fact_ok_sound : forall E M k K, know_ok SEGS E M k -> fact_ok k K = true -> kentry_ok SEGS E M K.
Proof using .
  intros E M k K HK H. destruct K as [| | | |e m|e lo hi| |[b1 k1] n1 [b2 k2] n2| |]; try discriminate; cbn [fact_ok] in H.
  -   apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    apply Z.ltb_lt in H1. apply Z.eqb_eq in H2. apply Z.leb_le in H3. cbn [kentry_ok]. split; [exact H1|].
    destruct (ealign_sound SEGS E M k e HK) as [Hr Hd].
    rewrite H2. apply Z.mod_divide; [lia|]. eapply Z.divide_trans; [|exact Hd]. apply pow2_divide_le. split; [apply Z.log2_nonneg | exact H3].
  -   destruct (xlo2 k e) as [l|] eqn:Hl; [|discriminate]. destruct (xhi2 k e) as [h|] eqn:Hh; [|discriminate].
    apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
    pose proof (xlo2_sound E M k e l HK Hl). pose proof (xhi2_sound E M k e h HK Hh). cbn [kentry_ok]. lia.
  -   cbn [kentry_ok]. exact (ranges_apart_x_sound SEGS E M k b1 k1 n1 b2 k2 n2 HK H).
Qed.

Lemma fact_sound : forall E cs R FULL model K,
  cs_ok E cs R FULL model -> fact_ok (kn cs) K = true -> cs_ok E (add_kn cs [K]) R FULL model.
Proof using .
  intros E cs R FULL model K HC H. unfold add_kn. apply cs_ok_set_kn; [exact HC|].
  constructor; [eapply fact_ok_sound; [exact (co_know _ _ _ _ _ HC) | exact H] | exact (co_know _ _ _ _ _ HC)].
Qed.

Lemma co_res_ylo_mono : forall (model : Model) (y y' : Z),
  y' <= y ->
  (exists rx : list (word * word),
     vm_reserved (m_vmmaps model) = segments_reserved SEGS ++ rx
     /\ Forall resx_entry_ok rx /\ (length rx <= n_resx A)%nat /\ sum_sizes rx <= resx_bytes A
     /\ Forall (fun iv => Z.max (KHI + 4096) y <= bv_unsigned (fst iv)) rx) ->
  (exists rx : list (word * word),
     vm_reserved (m_vmmaps model) = segments_reserved SEGS ++ rx
     /\ Forall resx_entry_ok rx /\ (length rx <= n_resx A)%nat /\ sum_sizes rx <= resx_bytes A
     /\ Forall (fun iv => Z.max (KHI + 4096) y' <= bv_unsigned (fst iv)) rx).
Proof.
  intros model y y' Hy (rx & R1 & R2 & R3 & R4 & R5). exists rx. split; [exact R1|]. split; [exact R2|].
  split; [exact R3|]. split; [exact R4|]. eapply Forall_impl; [|exact R5]. cbv beta. intros iv Hiv. lia.
Qed.

Lemma entails_sound : forall E cs ch R FULL model,
  cs_ok E cs R FULL model -> entails cs ch = true -> cs_ok E ch R FULL model /\ pc ch = pc cs.
Proof using .
  intros E cs ch R FULL model HC H. unfold entails in H.
  repeat match type of H with (_ && _)%bool = true => apply andb_prop in H as [H ?X] end.
  rename H into Hpc. apply Z.eqb_eq in Hpc. split; [|symmetry; exact Hpc].
  match goal with Hl : match s_log (a_ss ch) with _ => _ end = true |- _ => rename Hl into HL; destruct (s_log (a_ss ch)) eqn:HL'; [clear HL; rename HL' into HL|discriminate] end.
  match goal with Hr : list_eqb expr_eqb _ _ = true |- _ => apply (list_eqb_eq expr_eqb expr_eqb_eq) in Hr; rename Hr into Hregs end.
  match goal with Hm : list_eqb amap_eqb _ _ = true |- _ => apply (list_eqb_eq amap_eqb amap_eqb_eq) in Hm; rename Hm into Hmaps end.
  match goal with Ha : list_eqb pair_eqb (a_vis cs) _ = true |- _ => apply (list_eqb_eq pair_eqb pair_eqb_eq) in Ha; rename Ha into Hallow end.
  match goal with Hg : list_eqb pair_eqb (a_ghost cs) _ = true |- _ => apply (list_eqb_eq pair_eqb pair_eqb_eq) in Hg; rename Hg into Hghost end.
  match goal with Hb : expr_eqb (a_brk cs) _ = true |- _ => apply expr_eqb_eq in Hb; rename Hb into Hbrk end.
  match goal with Hf : afd_eqb _ _ = true |- _ => apply afd_eqb_eq in Hf; rename Hf into Hfd end.
  match goal with Ht : Bool.eqb _ _ = true |- _ => apply eqb_prop in Ht; rename Ht into Htid end.
  match goal with Hk : forallb _ (kn ch) = true |- _ => rename Hk into Hkn end.
  repeat match goal with Hz : Z.leb _ _ = true |- _ => apply Z.leb_le in Hz end.
  assert (HA : allowA E ch = allowA E cs) by (unfold allowA; rewrite Hallow, Hghost; reflexivity).
  assert (HH : hid E ch model = hid E cs model) by (apply hid_ext; symmetry; exact Hallow).
  destruct HC; constructor; rewrite <- ?Hregs, <- ?Hmaps, <- ?Hallow, <- ?Hghost, <- ?Hbrk, <- ?Hfd, <- ?Htid, ?HA; try assumption;
    try (eapply co_res_ylo_mono; [|exact co_res0]; lia).
  - unfold Mr. rewrite HH. unfold know_ok. apply Forall_forall. intros K Hin.
    pose proof (proj1 (forallb_forall _ _) Hkn K Hin) as HK. apply existsb_exists in HK as [K' [Hin' Heq]].
    apply kentry_eqb_eq in Heq. subst K'. exact (proj1 (Forall_forall _ _) co_know0 K Hin').
  - eapply holes_mono; [exact co_holes0 | lia].
  - lia.
  - destruct co_split0 as [Y HY]. exists Y. split; [lia | apply HY].
  - lia.
  - lia.
  - intros a. rewrite HH. replace (in_ghost E ch) with (in_ghost E cs) by (unfold in_ghost; rewrite Hghost; reflexivity). exact (co_zero0 a).
Qed.

Lemma ridx_lit : forall n, (n < 32)%nat -> ridx (Z_to_bv 5 (Z.of_nat n)) = n.
Proof using .
  intros n Hn. unfold ridx. rewrite Z_to_bv_unsigned. unfold bv_wrap.
  change (bv_modulus 5) with 32%Z. rewrite Z.mod_small by lia. lia.
Qed.

Lemma reg_sound : forall E cs R FULL model n,
  cs_ok E cs R FULL model -> (0 < n < 32)%nat ->
  getr R (Z_to_bv 5 (Z.of_nat n)) = edenot E (reg cs n).
Proof using .
  intros E cs R FULL model n HC Hn. rewrite (co_regs _ _ _ _ _ HC). unfold sr_get, reg.
  assert (Hnz : bv_eqb (Z_to_bv 5 (Z.of_nat n)) 0%bv = false).
  { unfold bv_eqb. apply Z.eqb_neq. rewrite Z_to_bv_unsigned. unfold bv_wrap.
    change (bv_modulus 5) with 32%Z. rewrite Z.mod_small by lia.
    replace (bv_unsigned (0%bv : bv 5)) with 0%Z by reflexivity. lia. }
  rewrite Hnz. rewrite ridx_lit by lia. reflexivity.
Qed.

Lemma lit_of_sound : forall E e z, lit_of e = Some z -> edenot E e = Z_to_bv 64 z /\ (0 <= z < two64)%Z.
Proof using .
  intros E e z H. destruct e; try discriminate. cbn [lit_of] in H. injection H as <-.
  split; [| unfold two64; apply Z.mod_pos_bound; lia].
  cbn [edenot]. apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod. unfold two64.
  rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma reg_lit_sound : forall E cs R FULL model n z,
  cs_ok E cs R FULL model -> (0 < n < 32)%nat -> reg_lit cs n = Some z ->
  getr R (Z_to_bv 5 (Z.of_nat n)) = Z_to_bv 64 z /\ (0 <= z < two64)%Z.
Proof using .
  intros E cs R FULL model n z HC Hn H. unfold reg_lit in H.
  destruct (lit_of_sound E (reg cs n) z H) as [He Hz]. rewrite (reg_sound E cs R FULL model n HC Hn), He. auto.
Qed.

Lemma regs_ok_respell : forall E sr R n e,
  regs_ok E sr R -> (0 < n < 32)%nat -> edenot E e = edenot E (nth n sr (ELit 0)) ->
  regs_ok E (sr_upd sr n e) R.
Proof using .
  intros E sr R n e HR Hn He.
  replace (sr_upd sr n e) with (sr_upd sr (ridx (Z_to_bv 5 (Z.of_nat n))) e) by (rewrite ridx_lit by lia; reflexivity).
  apply regs_ok_pin; [exact HR|].
  rewrite (HR (Z_to_bv 5 (Z.of_nat n))). unfold sr_get.
  assert (Hnz : bv_eqb (Z_to_bv 5 (Z.of_nat n)) 0%bv = false).
  { unfold bv_eqb. apply Z.eqb_neq. rewrite Z_to_bv_unsigned. unfold bv_wrap.
    change (bv_modulus 5) with 32%Z. rewrite Z.mod_small by lia.
    replace (bv_unsigned (0%bv : bv 5)) with 0%Z by reflexivity. lia. }
  rewrite Hnz, ridx_lit by lia. symmetry. exact He.
Qed.

Lemma regs_ok_set_n : forall E sr R n e v,
  regs_ok E sr R -> (0 < n < 32)%nat -> edenot E e = v ->
  regs_ok E (sr_upd sr n e) (regupd R (Z_to_bv 5 (Z.of_nat n)) v).
Proof using .
  intros E sr R n e v HR Hn He.
  replace (sr_upd sr n e) with (sr_upd sr (ridx (Z_to_bv 5 (Z.of_nat n))) e) by (rewrite ridx_lit by lia; reflexivity).
  apply regs_ok_set; [exact HR | | exact He].
  intros Hz. apply (f_equal bv_unsigned) in Hz. rewrite Z_to_bv_unsigned in Hz. unfold bv_wrap in Hz.
  change (bv_modulus 5) with 32%Z in Hz. rewrite Z.mod_small in Hz by lia.
  replace (bv_unsigned (0%bv : bv 5)) with 0%Z in Hz by reflexivity. lia.
Qed.

Lemma fresh_ok_parts : forall cs, fresh_ok nx0 cs = true ->
  AP.sr_vars_lt (nxt cs) (s_regs (a_ss cs)) = true /\ AP.kn_vars_lt (nxt cs) (kn cs) = true
  /\ maps_vars_lt (nxt cs) (a_maps cs) = true /\ pairs_vars_lt (nxt cs) (a_vis cs ++ a_ghost cs) = true
  /\ AP.expr_vars_lt (nxt cs) (a_brk cs) = true /\ fd_vars_lt (nxt cs) (a_fd cs) = true /\ (nx0 <= nxt cs)%nat.
Proof using .
  intros cs H. unfold fresh_ok in H.
  repeat match type of H with (_ && _)%bool = true => apply andb_prop in H as [H ?X] end.
  apply Nat.leb_le in X. repeat split; try assumption.
  unfold pairs_vars_lt in *. rewrite forallb_app. apply andb_true_intro. split; assumption.
Qed.

Lemma allowA_agree : forall b E E' cs, env_agree b E E' -> pairs_vars_lt b (a_vis cs ++ a_ghost cs) = true -> allowA E' cs = allowA E cs.
Proof using .
  intros b E E' cs Hag H. unfold allowA. rewrite !flat_map_concat_map. f_equal. apply map_ext_in. intros p Hin.
  pose proof (proj1 (forallb_forall _ _) H p Hin) as Hp. apply andb_prop in Hp as [H1 H2].
  unfold allow1, sh_lo, sh_hi, uE. rewrite <- (edenot_agree' b E E' _ Hag H1), <- (edenot_agree' b E E' _ Hag H2). reflexivity.
Qed.

Lemma in_allow_agree : forall b E E' cs, env_agree b E E' -> pairs_vars_lt b (a_vis cs) = true -> in_allow E' cs = in_allow E cs.
Proof using .
  ltac2:(KReplay.run1z (kr_t_AsanPlanSound ()) [] "#%>dp%1p%2p%3p%4p%5p'2g00PFg0000S10Q10g01K2g01LCf3f2f1O3g004NS11g00JIS12g01MVf4g01NoS13f1O1O2g00JiS14O3g01P@g0040S15Q!sU$QBS16f3f2O2Q16f4!s/%5Q13f3O1g00B<g004hg001DS17Q17O2S18O1S19g01RbQ18Q19Q11!sw%SDS1:!s:$8g00UDS1;g01S`S1<f9g01U8S1=Q!so$f0O3S1>O2Q!sB'US1?!sB/@O2O2i201ppB0120f0O3Q14O3!t=+V2S1Ag01VOS1B!tE%Q1;g00X1S1Cg01VkS1Df8Q1>O2S1Ef4O2g01X?S1Ff4g00TgS1GQ1EQ!sL%!t@$S1HO2O2!tB&1O3Q!t&-Q!s}$X\S1If8f0O2S1Jf4O2Q!sw%1Z9S1K!s@'L!sn1O2Q1A!ss2Q1Df9!tm&M!so+Q1GQ1M!sB&!tc&N!tc@Q1If9!tD%O!sm-K!s;'P!tY3O3i211HpB1121i221l!sD$2!vz%Q!x4'!t+$<!v`&!s0&@!sr,g00A0Q!y#%Q!wd&g00IoS1R!sm$!uf5Ef!v#$Ff3Q!w//Q!sf%!sS2J!sS-L!sS2!s5+1!zC/!u03:!u0+:!u00!yc2!tx7Mf5!tK%5Q!wDDO!sR-P!xeI!th%S1S!sa-GQ1S!sB&!xe&T!xeD:!xP%U!sm-K!s;'V!xe5!x`%!vK9;!vK+;!xU3[hS1WQ18!#4%$!xY+18`S1X!se,!~;'3!un%!s:$?!s:/O2S1Y!tF3<!tF+<!wk12O3S1Zf0!yl$79S1[!u/'Y!x'0Z!s4$O2Q!sG,!t#'!t`'!sF&!s:$?!s:/O2!sq0!th1=!th+=!th13!yU5A!xJ,!v$-5O3S1\O2S1]f7!wh%7!xW$]!sO&?!sO/^O2!s$%!yG6!vD%S1_f8!sn%8!sn$_!sB&@!sa'!tp&4!z9+!y@';f5O2!tS-K!s8%!t=8If<f0O2!t9-K!s8%!t03O!us4<Q!uf%`!uf1`!sB&!uY?!w5%S1a!uY1a!sB&!uYE<!uY4<!uY>=!uY4=!uY9O3f0!yo0>!xO,6!yo'>!x:,6!yoD@!yo+@!yo16!yo+X!sD&!t7'8O3O2S1b!s=&?!s=1c!~}%!{f+b!tK0c!|/5<fA!t&,9!sC%!sX-!sE$?!sE<!xa1!tt-:O3S1dO2S1ef<!vx%<!x3$e!sO&?!sO/f!x{>A!x{&gf=!sn%=!sn$g!sB&!x{39!x{4@f:O2!tS-K!s8%!x{:A!x{$!t9,K!s8%!t03O!us4AQ!uf%h!uf1h!sB&!uY?B!uY&i!uY1i!sB&!uYEA!uY4A!uY>B!uY4B!uY9!{V/<fC!xL,;!y>6D!xB,<!sE+g00@9S1jg01[Vg009Rg00:0S1kQ!s%1g00:UO1O1O1S1l!s/%O1S1mO1S1ng00;:S1ofD!tR,=O3S1pO2Q1n!zL5g008hS1qQ1m!#;I$rf@!uf%@!vy$rQ!sB$Q!sy%!u-'>O3S1s!v$%S1t!v]8!s]'E!wz$O2S1ufA!t%%A!t%$u!sJ0!x&&S1v!v}-!u1$w!x20Gg01\9S1xp,1AO1g00e7S1yQ1rg00=iQ1lO1S1zO2O2!u@1!sW&Q1yQ1tQ!sH%!u/8!sR2u!sR&S1{!u61!sK/v!sK+|!u53}O!{j4!um-=!vp,!sf%~f@O2S20!u/,~!sW0!w<'21!w<@F!w<'22!u+022!sJ0!w<'23!u,224!w<1!ue1~Q!w$,S25!w'821!w'M22!v^'26!w'<23!sK+7!t|38!s>%9O3i231b!sA$3Q1j!{Z$!zy0!sU$:!{t8!w;2rO2S2;!u4%!zB,!ud;;!ud0!xc%29O3!tY%f;f5O1!t?-!w}:D!w}+<!z|02<!sJ0!w}+=!v#-<!#Fm5!ts2<Q!|$B2=!u=-!s~,O!u'8u!sm-v!tWB{!sR-|!t'3O3g00?\S2>!v=$2g01]OS2?!tC$w!vl$S2@Q1AQ24Q28O2S2Af0O6!vn&2?Q2@O1!s-$AO1O!xg%!s>$!u+522fB!tX%BQ!{\0>O3S2B!sU46!sU-7!sU3CO2O!xA%1Q12f0!tA9!x$+H!xL+DfC!s|%!wj$2D!sJ0!xL+E!t>-?O3S2F!xOCD!|1+G!t00!sK0E!sK+H!t/3IO2O1S2J!zv+0!{Z$?Q2B!w#&CO1O2S2Kg01]mS2LQ2BQ!u~$!wT+K!u|BG!u|+M!vz,1GQ2M!sJ0!u|+N!w<1!uyCM!uT+O!t,0!sK0N!sK+P!t+1O2!yW/J!xJ+!u}&!y43DfD!t1%DQ!wt0@O3!vN%!sW3G!sW-H!sW3O2S2Qf0!wC5F!wC&I!sJ%RQ2LQ2FQ!wu$6!to@M!xu,!vg0?!to;O!sW-P!sW3O2Q2RO3Q!}_'!tc$Q!tI9!x:+I!x^+S!us,1GQ2S!sJ0!x^+T!vfF!x>3S!x>+U!t20!sK0T!sK+V!w@7W!#3Y1Q!w;&W!#3Y1!w-8SfE!tE%EQ!u70AO3O1S2X!sZ7U!sZ-V!sZ5Y!#3c6!w0@K!w0+ZfF!t%%F!w0$Z!sJ0!w0+[!tC-B!tC%\!w3FZ!vf+]!t50!sK0[!sK+^!t45_!#3m$`!{P/A!w3$X!w;&Y!wZ%ag01^IS2bQ2XQ!v0$!wh+a!v-EJ!v-+c!w1,1GQ2c!sJ0!v-+d!wK3!v'Fc!u^+e!t20!sK0d!sK+f!t13!#3w0`!#3w,!v/%!yM5ZfG!t6%GQ!x00CO3S2gO1O1S2h!sb:]!sb-^!sb1!s_%iO2!#4/0!tT%\!w]&_!w]%jQ2bQ2\Q!x7$6!u#Cc!y<,!w%0!x{$!t#&!s\5e!s\-f!s\5O2Q2j!vW,h!vW/!|:%!x&D!xr+L!y>+k!wo+lfH!tM%H!s]4GQ2k!sc0!yW+m!se+n!u$-DO3S2o!v~%pO!vG=!sy+M!t^+q!tT02q!sJ0!tE+r!t;1!vs=!zV3q!t~+s!ue<2r!sK+t!t65O2S2u!yF-2gg01^fS2vQ!zJ$!y3/gQ2i!uu>2k!z[-m!z[5!s\:l!s\-n!s\5O2!y;,p!|l0!so3qfI!so%IQ!vp0EO3S2wf0!x$GN!x$+x!st,1GQ2x!sJ0!x$+y!t63z!y=%{!x-Ix!wa+|!t=0!sK0y!sK+}!t<1!t9%~!#i\$!x-'oQ2vQ!zl$6!vI=k!yD,!wp0DO3Q2oO2Q2u!w<,{!w<@xfJ!sq%JQ!v+0F!#Cp42|!sR-}!sR1O2S30!~YVO!ww'3!#Qe&S32!t5,!~Y531!sc0!x8'3!#QS'34!th1S35!w/$36!w/1z!w/$z!|22w!uk4s!zU-t!x/2!sZ%zQ!x3%!w7&36!w7?31fK!sv%KQ3!#Ln-GO3S37!sU42!sU-4!sU1O!#R%?P!vx+8!si,1GQ38!sJ0!#`B'!t$/f0!vJ035Q2vQ!vf$!vJ'!x[$!uR6!x$+!uR0FO3Q35!vB$37!v6$!#w_9S!#h5'S!#h50IO!#n~1f1!yyKR!v#+9!y:+:fN!tw%N!yy79!sc0!yy+!#Va&S3<!th-JO3S3=!wRAS!tQ+>!tG03>!sJ0!t8+?!t-1!u`B3>!tg+@!uN<3?!sK+A!t+1O2O3S3B!#vg%3B!zy-A!u?6!#^p&L!#^p%3C!uI1!sT1?!sT1O2S3D!s,%Ef!#_~&!uJ8C!t}&!uG=!#Sr&!su%!#TI33@fO!sa%OQ!ui0K!#j5/3E!w|<T!w|+G!sq,1GQ3G!sJ0!w|+H!t33!t-$!#V2B3G!u`'!t2/!sH0H!u`-!u;1O3i242E1!x'$4i252I!$%Z$5!#j/+!|p1R!|p+R!|p1H!|p&S3I!xp-4!|tKQ!vK+J!uF'M!uF%M!|q7J!s`0!va&!u]5IO3S3K!|k839!t/,3;!sZ1!sR4:!sR-<!sR1O2S3LO3S3M!{h'MQ3=!#4S>V!va+V!va1L!va+N!va/f1O2S3O!#3#>V!v\+PfQ!tx%Q!vF$P!sJ0!z%+Q!tD-MO3S3R!y|CP!w\'!t,/!sH0Q!wE5M!v=%SO3S3T!v='T!#3#>V!#3#+O!#3#&U!uI1U!sT0?!sT1O2S3V!s,%WQ1!#i{>3U!uHDV!#3$/Xf!s,$Y!~Y,W!wV<W!wV+ZfR!t,%R!u3$Z!sJ0!wV+!#On-N!~Y+X!w[C!#Tx&!t20!sH0[!w[5N!vv'\!$/D%4!~PAU!zm+U!zm1K!zm+]!~P14O2S3^!zn?U!v>+_fP!u2%P!v>$_!sJ0!v>+`O!|42!v6A_!v6'!t&/!sH0`!v65L!zk%aO3S3b!zk'bQ3R!~&?Y!v;+Y!v;1O!v;+c!#A%&^!#?]OY!vA+!#V|&fT!uD%T!#5g6d!s`0!#5g;PO3S3eO2S3fO3S3g!u^'g!}K?Y!}K,R!yS'h!t\03h!sT0?!sT1O2S3i!s,%j!y4&k!}N=h!ueC3i!}N0l!sy&m!}O,j!#>Z&3l!w5KZ!w5+n!tN'U!tN%U!w57n!s`0!w5<!$<f%S3o!|zIX!ye+X!ye1N!ye+p!ye/!#<OMX!uW+!#V4&fS!uW%S!uW7q!s`0!uW<OO3S3rO2S3sO3S3t!yf'tQ3e!|F?\!u_+\!u_1R!u_+u!u_,3!t5$v!t''v!zk?\!zk,U!wD'wfW!ua%W!uR$w!sT0?!sT1O2S3x!s,%y!yp&z!zk=w!vj'!t//!sH0x!zk0{!sy&|O2S3}!za$!t+$3{!#9T$~O2S40!yCI[!vb+[!vb1!$E1&S41!vb-^O3S42!vb&42g00MRS43!t#$4!wo-Af0Q!tn$44Q44!#O,&Q!sP7Q14f0O2S45Q45!sP'S46!sS5f0!#bu+S47Q!$Fn%4O2S48Q3^g01_IS49Q14!#P4$A!{5B[!xU,T!xU&4:!wS'V!wS%V!{?64:!sj0?!sj1O2S4!#~H-S4<!ts&=Q49Q4<O1S4>!tn/4:!t<,4;!sZ%?!sZ&@!sZ$?O1S4A!#U|-4@Q4=O2S4BQ4BO3e!v5$4!s+$5Q!wz/!w$$g01C=S4CO2S4DO3S4E!x2'E!w[644!x0%!yj$Q!s\%FO2S4G!x8>45!#3R%!sQ%H!sQ=f0Q!sE44<!y&-4!xx-Q!$LD+4Q4<!v;%I!ux$<!ti&Jg01_gS4K!vz&LO6S4MQ3^Q!xz,4=Q!w:$4@Q!vf-4B!vi'JO2S4N!vf2n0112301020101f2f1O2i262b0pB2126!w:0!#6S14CQ3rO2S4OO3S4P!w5'P!#5&+!#4K-!sW$f1O2S4QO3S4R!sV'R!sJ'!~F$1AQ3y!ul&SQ!~G%T!~G4!xl24C!ya&UO3S4V!t$'V!xg;Q4S!}r&W!x]D4S!}r%X!}N,Y!x_8!s}%14!#Zr+!~k74!~?/ZQ48!uk&4?!uk&[!uA&\!{|$[O1S4]O6!xYN[!|D&^!|AB4C!t@&_O3S4`!vS'`!vS?!{_%a!vSA!sF?f0!sE-S4b!|&'?!vA/Q!}<,S4c!|M9!y>$!w`%d!|W,j!t=-2p-0f0g00ZhS4eg010[S4f!{W&0020000i271!vC%7g00gGS4gQ4Cf0O6S4hQ4fg01`FS4i!tF2Q3{O2S4j!#`Q$!|8$1Q4JQ4LO6!wG$K!#4~%kO6S4l!x'Q!}^$m!}^F!}X5!sLIQ!#KO'4DQ3aO3S4n!xl'n!#I?+!#H`'4DQ3fO3S4o!sL'o!v-'AQ!#Ey$3l!yb&pO2Q!#CL5!#3@'4DQ3sO3S4q!sr'q!#3554D!#@Z$4r!sL'r!t@-z!zE&sQ!#>A5!{K+4D!#=b%!#BK&4t!zm7G!#=S@4H!#7O-!sF7!~-/u!zj645Q1!t0-8!y>'S4v!y-HN!#;C>4DQ!#;3$w!u['w!u[:!|`-x!tt,46Q4I!zx,!tH4N!zEX!x]0!#8l$y!tn'y!x]9!#8b$z!sL'z!s@'sQ!#8L>4DQ!#8A${!s_'{!uu:W!xRBX!sF54uQ4vQ4\Q4]!wd@^!wd@_O3S4|!tm'|!tm:!#6024<Q!#9\'!#5r/AQ14!#4+%}!#EZ%{!#9g-hQ4fQ!#4^'4}Q!#4S2[Q4kO6!xa>!#4$~!yUK!#dI,4CQ3KO2Q3LO3S4~!vg'~!#as+!#a<'4QQ3SO3S50!sL&50!vU-AQ3WQ4CO2Q3YO2Q!#Zu5!#5m+U!#5m$51!so'1!#5m6U!#5m$5!#JK&52!t=1j!#5j$53Q3m!#5mBU!#5m$54!sr'4!|67U!#5m$55!sL'5!s@'W!#5b@U!#5b$56!s_'!#KB5Q4X!#6]$!#tE-!#=X7!#NM%!#@x7!#@b'4@!sH$Q49Q4@!#57$!|Y2!tD&^!#57?U!#57$57!u0'7!u094s!u%@!sE74cQ4M!{h+!tl=!#5[cU!#5[$58!u:'8!xK94QO3S59!sL'9!xK-!#5[>U!#5[$5:!s_':!vA:!#5;67Q48!ur>^!w`@_O3S5;!tE';!tE:!#D=54bQ4l!tE>!#A5~!#A5,_!~F&<!u9'<!~F7_!~F&=!sL'=!s@&1AQ53Q!#A&D_!~;&>!sg'>!xn7_!~;&?!sL'?!s@'a!~;A_!~;&@!s_'@!wO7a!#@wAa!#@wAa!#@w,5A!#::54G!#@w/!#:f&!sF,d!sF/!#Hy$4C!sF$!#Hy$Q4fQ4e!#Ho0!sT$7Q4g!#MP$6S5B!#;$0j!s{$!#HU9kO6S5C!#BEGm!#44?_!#44%D!w%'D!va:!#V=2!v?2!#Uk?4d!wI/!u_54}!u_?!uG6!#4gc_!#4g%!#YA&5E!zw9!#4g$F!sL'F!v/-!#4g>_!#4g%G!s_'G!vt:!#4g55AQ5C!#3H:m!#4g?_!#4g%!%$5%Q5H!ws,!#GC-!w_0!#Ps,!#ZL&4?!#ZL%!wQ4!tU,!#B+~!#B+H!sL2G!sL/2!sL$!s+]Q1ofCQ2:O2g01`eS5IfEfD!s9$fAf0O6O6!sI%1pO2Q!sD+1pfAf1!sD%1!vk&!#cP+!sH%O2S5Jf?!#aj$?Q1GQ5J!sB%2!$nH%O!$oa6!$aP$S5K!$`J/5K!sB&!#kg%O!#g%&!$`C+!sg%IfCf=O2!tF-K!s8%!t=8IfDf0!$a]/K!s8%!t03O!uY4D!uY&L!uY1L!sB%!uY@!$m@$S5M!uY1M!sB&!uYED!uY4D!uY>E!uY4E!uY9O3ei282H!s=%8i292H1!s2$9f1f0O2n200100001012!s/$00i2:2Hp!yd$:i2;2H!%2O$;!s+$:!s^=!sX$1!yU-!u-2Sf6!u$%6Q!%-k-Q!%,D$3f2O3S5N!#{i5U!s_-!$Vl,Q5!$#V'!wX5!%-_$S5O!sb-GQ5O!sB&!wX2Q!tF8If;!w/$!sh,K!s8%!tR4!#3X&!vz%5!s+$!wQ'0f2O!~6%!#4j&16f4f3!%3^$6f5!s1%!wq$<1z!s\$<O!sj%1i2=3Hag!s3$=i2>2cs!s2$>i2?2E'!s2$?i2@1E!s1$@!s+$3o").
Qed.

Lemma in_ghost_agree : forall b E E' cs, env_agree b E E' -> pairs_vars_lt b (a_vis cs ++ a_ghost cs) = true ->
  in_ghost E' cs = in_ghost E cs.
Proof using .
  intros b E E' cs Hag H. apply functional_extensionality. intros z. unfold in_ghost.
  unfold pairs_vars_lt in H. rewrite forallb_app in H. apply andb_prop in H as [_ H].
  induction (a_ghost cs) as [|p l IH]; [reflexivity|]. cbn [existsb forallb] in H |- *.
  apply andb_prop in H as [Hp Hl]. apply andb_prop in Hp as [H1 H2].
  unfold uE in *. rewrite <- (edenot_agree' b E E' _ Hag H1), <- (edenot_agree' b E E' _ Hag H2), (IH Hl). reflexivity.
Qed.

Lemma hid_agree : forall b E E' cs model, env_agree b E E' -> (nx0 <= b)%nat -> pairs_vars_lt b (a_vis cs ++ a_ghost cs) = true ->
  hid E' cs model = hid E cs model.
Proof using argH_agree.
  intros b E E' cs model Hag Hle H. apply functional_extensionality. intros a. unfold hid, vis.
  assert (H' : pairs_vars_lt b (a_vis cs) = true).
  { unfold pairs_vars_lt in *. rewrite forallb_app in H. apply andb_prop in H as [H _]. exact H. }
  rewrite (in_allow_agree b E E' cs Hag H'). rewrite (argH_agree E E' a) by (eapply env_agree_le; eassumption). reflexivity.
Qed.

Lemma maps_match_agree : forall b E E' ms l, env_agree b E E' -> maps_vars_lt b ms = true ->
  maps_match E ms l -> maps_match E' ms l.
Proof using .
  intros b E E' ms. induction ms as [|m ms IH]; intros l Hag H HM; cbn [maps_match] in *; [exact HM|].
  cbn [maps_vars_lt forallb] in H. apply andb_prop in H as [Hm Hr]. apply andb_prop in Hm as [H1 H2].
  unfold uE, amap_den in *. rewrite <- (edenot_agree' b E E' _ Hag H1), <- (edenot_agree' b E E' _ Hag H2).
  destruct (is_fog m).
  - destruct HM as [HM|(iv & l' & -> & Hsz & HM)]; [left; exact (IH _ Hag Hr HM) | right].
    exists iv, l'. split; [reflexivity|]. split; [exact Hsz | exact (IH _ Hag Hr HM)].
  - destruct HM as (l' & -> & HM). exists l'. split; [reflexivity | exact (IH _ Hag Hr HM)].
Qed.

Lemma holes_agree : forall b E E' y l ms,
  env_agree b E E' -> maps_vars_lt b ms = true -> Forall (hole_ok E y l) ms -> Forall (hole_ok E' y l) ms.
Proof using .
  intros b E E' y l ms Hag Hv H. apply Forall_forall. intros m Hin Hh.
  pose proof (proj1 (forallb_forall _ _) Hv m Hin) as Hm. apply andb_prop in Hm as [H1 H2].
  unfold hole_ok, uE in *. rewrite <- (edenot_agree' b E E' _ Hag H1), <- (edenot_agree' b E E' _ Hag H2).
  exact (proj1 (Forall_forall _ _) H m Hin Hh).
Qed.

Lemma fds_ok_agree : forall b E E' f model,
  env_agree b E E' -> fd_vars_lt b f = true -> fds_ok E f model -> fds_ok E' f model.
Proof using .
  intros b E E' f model Hag Hv H. destruct f as [|k len off|]; try exact H.
  cbn [fd_vars_lt] in Hv. apply andb_prop in Hv as [Hl Ho].
  destruct H as [p [c (H1 & H2 & H3 & H4 & H5)]]. exists p, c.
  unfold uE in *. rewrite <- (edenot_agree' b E E' _ Hag Hl), <- (edenot_agree' b E E' _ Hag Ho).
  destruct Hag as [_ Heb]. rewrite <- Heb. repeat split; assumption.
Qed.

Lemma cs_ok_agree : forall E E' cs R FULL model,
  env_agree (nxt cs) E E' -> fresh_ok nx0 cs = true ->
  cs_ok E cs R FULL model -> cs_ok E' cs R FULL model.
Proof using SINV_agree argH_agree.
  intros E E' cs R FULL model Hag Hf HC.
  destruct (fresh_ok_parts cs Hf) as (Fsr & Fkn & Fmaps & Fallow & Fbrk & Ffd & Fle).
  pose proof (hid_agree (nxt cs) E E' cs model Hag Fle Fallow) as HH.
  pose proof (allowA_agree (nxt cs) E E' cs Hag Fallow) as HA.
  destruct HC; constructor; rewrite ?HA; try assumption.
  - eapply regs_ok_agree'; eassumption.
  - unfold Mr. rewrite HH. eapply know_ok_agree'; eassumption.
  - eapply fds_ok_agree; eassumption.
  - eapply maps_match_agree; [exact Hag | exact Fmaps | assumption].
  - eapply holes_agree; [exact Hag | exact Fmaps | assumption].
  -   apply Forall_forall. intros m Hin Hk.
    pose proof (proj1 (forallb_forall _ _) Fmaps m Hin) as Hm. apply andb_prop in Hm as [H1 H2].
    unfold amap_den. rewrite <- (edenot_agree' (nxt cs) E E' _ Hag H1), <- (edenot_agree' (nxt cs) E E' _ Hag H2).
    exact (proj1 (Forall_forall _ _) co_none0 m Hin Hk).
  - apply Forall_forall. intros m Hin Hk a Ha.
    pose proof (proj1 (forallb_forall _ _) Fmaps m Hin) as Hm. apply andb_prop in Hm as [H1 H2].
    rewrite <- (edenot_agree' (nxt cs) E E' _ Hag H1), <- (edenot_agree' (nxt cs) E E' _ Hag H2) in Ha.
    exact (proj1 (Forall_forall _ _) co_kinds0 m Hin Hk a Ha).
  - rewrite <- (edenot_agree' (nxt cs) E E' _ Hag Fbrk). assumption.
  - intros a. rewrite HH, (in_ghost_agree (nxt cs) E E' cs Hag Fallow). exact (co_zero0 a).
  - eapply SINV_agree; [eapply env_agree_le; [exact Hag | exact Fle] | assumption].
  - intros E2 Hag2. apply co_isp0. eapply env_agree_trans; [eapply env_agree_le; [exact Hag | exact Fle] | exact Hag2].
  - intros a Ha. apply co_argh0. rewrite <- (argH_agree E E' a) in Ha by (eapply env_agree_le; [exact Hag | exact Fle]). exact Ha.
Qed.

Lemma fresh_ok_mono : forall gb cs, (nx0 <= gb)%nat -> fresh_ok gb cs = true -> fresh_ok nx0 cs = true.
Proof using .
  intros gb cs Hle H. unfold fresh_ok in *.
  repeat match type of H with (_ && _)%bool = true => apply andb_prop in H as [H ?X] end.
  apply Nat.leb_le in X.
  repeat (apply andb_true_intro; split); try assumption. apply Nat.leb_le. lia.
Qed.

Lemma run_block_sound : forall gb bfuel stops cs cs' E R FULL model T,
  (nx0 <= gb)%nat ->
  run_block SEGS IT gb KC bfuel stops cs = Some cs' -> cs_ok E cs R FULL model ->
  (forall E' R' FULL' model',
      env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> cs_ok E' cs' R' FULL' model' -> m_fs model' = m_fs model ->
      srealizes SEGSr (cfg R' (pc cs') FULL' model') T) ->
  srealizes SEGSr (cfg R (pc cs) FULL model) T.
Proof using HS HULL_ok IT_ok SEGS_in_hull SEGS_wx VSEGS_nx SINV_agree SINV_frame XB XE XN argH_agree argH_high.
  intros gb bfuel stops cs cs' E R FULL model T Hgb Hrb HC Hk.
  rewrite run_block_eq in Hrb.   unfold run_block_ref in Hrb.
  destruct (fresh_ok gb cs) eqn:Hf0; [|discriminate].
  pose proof (fresh_ok_mono gb cs Hgb Hf0) as Hf.
  destruct (fresh_ok_parts cs Hf) as (Fsr & Fkn & Fmaps & Fallow & Fbrk & Ffd & Fle).
  pose proof (co_regs _ _ _ _ _ HC) as HR. pose proof (co_know _ _ _ _ _ HC) as HK.
  unfold kn in HK, Fkn. unfold nxt in Fsr, Fkn, Fmaps, Fallow, Fbrk, Ffd, Fle, Hk.
  destruct (a_ss cs) as [p sr log k nx rsv] eqn:Hss.
  cbn [s_know s_regs s_pc s_next] in Hrb, HR, HK, Fsr, Fkn, Fmaps, Fallow, Fbrk, Ffd, Fle, Hk.
  set (ss' := sym_execTX SEGS IT KC bfuel true stops (SS p sr [] k nx)) in Hrb.
  destruct (carry (s_log ss') (s_know ss') []) as [[kn' scs] hs] eqn:Hc.
  destruct scs; [|discriminate]. injection Hrb as <-.

  set (H := hid E cs model). set (MR := Mr E cs model FULL).
  rewrite sr_vars_lt_eq in Fsr. rewrite kn_vars_lt_eq in Fkn.
  pose proof (runTX_sound SEGS IT KC bfuel stops p sr k nx E MR (seg_rom SEGSr) R IT_ok HR HK Fsr Fkn) as HX.
  cbn zeta in HX. fold ss' in HX. destruct HX as (E' & R' & Hag & Hle & HR' & Hlf & HK' & Hms & _).
  assert (Hagc : env_agree (nxt cs) E E') by (unfold nxt; rewrite Hss; exact Hag).
  pose proof (cs_ok_agree E E' cs R FULL model Hagc Hf HC) as HC'.
  assert (HH : hid E' cs model = H).
  { unfold H. eapply hid_agree; [exact Hagc | unfold nxt; rewrite Hss; exact Fle | unfold nxt; rewrite Hss; exact Fallow]. }
  unfold cfg_of, pc. rewrite Hss. cbn [a_ss s_pc].
  apply (srz_msteps_restricted_T SEGS H (H_off_segments_cs E cs model) SEGS_wx VSEGS VSEGS_nx (allowA E cs)
           (mkst R (Z_to_bv 64 p) FULL (seg_rom SEGSr)) _ model T
           (lazy_cover_cs E cs R FULL model HC) (A_wf_allowA E cs) (co_minv _ _ _ _ _ HC) (co_halt _ _ _ _ _ HC) Hms).
  intros model' Hinv' Hsame Hclean.
  assert (HKc : know_ok SEGS E' (mem_denot E' MR (s_log ss')) kn').
  { eapply (carry_sound SEGS E' MR); [exact Hc | exact Hlf | exact HK' | constructor]. }
  set (FULL' := munrestrict H FULL (mem_denot E' MR (s_log ss'))).
  assert (Hmr' : Mr E' cs model FULL' = mem_denot E' MR (s_log ss')).
  { unfold Mr, FULL'. rewrite HH. apply mrestrict_munrestrict_clean. intros a Ha. exact (Hclean a Ha). }
  assert (Flec : (nx0 <= nxt cs)%nat) by (unfold nxt; rewrite Hss; exact Fle).
  assert (Fallowc : pairs_vars_lt (nxt cs) (a_vis cs ++ a_ghost cs) = true) by (unfold nxt; rewrite Hss; exact Fallow).
  specialize (Hk E' R' FULL' model' (conj (env_agree_le _ _ _ _ Hag Fle) Hag)).
  unfold cfg_of, pc in Hk. cbn [with_ss a_ss mk_ss s_pc] in Hk.
  replace (unrestrict H (ms_mem (mkst R (Z_to_bv 64 p) FULL (seg_rom SEGSr)))
             (mkst R' (Z_to_bv 64 (s_pc ss')) (mem_denot E' MR (s_log ss')) (seg_rom SEGSr)))
    with (mkst R' (Z_to_bv 64 (s_pc ss')) FULL' (seg_rom SEGSr)) by reflexivity.
  apply Hk.
  - eapply cs_ok_frame; [exact HC' | exact Hsame | | exact HR' | reflexivity | | ].
    + rewrite (allowA_agree (nxt cs) E E' cs Hagc Fallowc). exact Hinv'.
    + cbn [mk_ss s_know]. rewrite Hmr'. exact HKc.
    + intros a Ha. rewrite HH in Ha. unfold FULL', munrestrict. rewrite Ha. reflexivity.
  - pose proof (same_but_materialized_frame _ _ Hsame) as Hfr. apply Hfr.
Qed.

Lemma run_block_gc_sound : forall gb bfuel stops cs cs' E R FULL model T,
  (nx0 <= gb)%nat ->
  run_block_gc SEGS IT gb KC bfuel stops cs = Some cs' -> cs_ok E cs R FULL model ->
  (forall E' R' FULL' model',
      env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> cs_ok E' cs' R' FULL' model' -> m_fs model' = m_fs model ->
      srealizes SEGSr (cfg R' (pc cs') FULL' model') T) ->
  srealizes SEGSr (cfg R (pc cs) FULL model) T.
Proof using HS HULL_ok IT_ok SEGS_in_hull SEGS_wx VSEGS_nx SINV_agree SINV_frame XB XE XN argH_agree argH_high.
  intros gb bfuel stops cs cs' E R FULL model T Hgb H HC Hk. unfold run_block_gc in H.
  destruct (run_block SEGS IT gb KC bfuel stops cs) as [cs1|] eqn:Hrb; [|discriminate]. injection H as <-.
  eapply run_block_sound; [exact Hgb | exact Hrb | exact HC |].
  intros E' R' FULL' model' Hag HC1 Hfs. rewrite <- (pc_cs_gc gb cs1). apply (Hk E' R' FULL' model'); [exact Hag | apply cs_gc_ok; exact HC1 | exact Hfs].
Qed.

Lemma u_small : forall z, (0 <= z < 2 ^ 64)%Z -> bv_unsigned (Z_to_bv 64 z) = z.
Proof using . intros. apply u64_lit. assumption. Qed.

Lemma nth_sr_vars_lt : forall b sr r, AP.sr_vars_lt b sr = true -> (r < 32)%nat -> AP.expr_vars_lt b (nth r sr (ELit 0)) = true.
Proof using .
  intros b sr. induction sr as [|x t IH]; intros r H Hr; [destruct r; reflexivity|].
  cbn [AP.sr_vars_lt] in H. apply andb_prop in H as [H1 H2]. destruct r as [|r]; [exact H1|]. cbn [nth]. apply IH; [exact H2 | lia].
Qed.

Lemma node_fresh_sound_pf : fresh_stmt.
Proof using SINV_agree argH_agree.
  intros r logc base cs cs' E R FULL model T HC _ Hn Hk. cbv beta in Hn. unfold node_fresh in Hn.
  set (b := match base with Some b => b | None => ELit 0 end) in Hn.
  set (e := esub (reg cs r) b) in Hn.
  destruct (Nat.ltb 0 r && Nat.ltb r 32 && Z.leb 0 logc && Z.leb logc 40 && Z.leb logc (ealign (kn cs) e)
            && AP.expr_vars_lt (nxt cs) b && AP.expr_vars_lt (nxt cs) e && fresh_ok nx0 cs)%bool eqn:Hc; [|discriminate].
  apply andb_prop in Hc as [Hc Hfresh]. apply andb_prop in Hc as [Hc Hve]. apply andb_prop in Hc as [Hc Hvb].
  apply andb_prop in Hc as [Hc Hal]. apply andb_prop in Hc as [Hc H40]. apply andb_prop in Hc as [Hc H0].
  apply andb_prop in Hc as [Hr0 Hr32].
  apply Nat.ltb_lt in Hr0. apply Nat.ltb_lt in Hr32. apply Z.leb_le in H0. apply Z.leb_le in H40. apply Z.leb_le in Hal.
  destruct (xlo2 (kn cs) e) as [lo|] eqn:Hlo; [|discriminate].
  destruct (xhi2 (kn cs) e) as [hi|] eqn:Hhi; [|discriminate].
  injection Hn as <-.
  set (c := 2 ^ logc) in *. set (v := nxt cs) in *.
  pose proof (co_know _ _ _ _ _ HC) as HK.
  pose proof (xlo2_sound E _ (kn cs) e lo HK Hlo) as Hlo'.
  pose proof (xhi2_sound E _ (kn cs) e hi HK Hhi) as Hhi'.
  destruct (ealign_sound SEGS E _ (kn cs) e HK) as [Hea Hdiv].
  assert (Hc : 0 < c) by (unfold c; apply Z.pow_pos_nonneg; lia).
  assert (Hc2 : c <= 2 ^ 40) by (unfold c; apply Z.pow_le_mono_r; lia).
  assert (Hcd : (c | bv_unsigned (edenot E e))%Z).
  { eapply Z.divide_trans; [|exact Hdiv]. unfold c. apply pow2_divide_le. lia. }
  destruct Hcd as [q Hq].
  pose proof (u64_range (edenot E e)) as Hue.
  assert (Hq0 : 0 <= q) by nia.
  assert (Hq64 : q < 2 ^ 64) by nia.
  set (a := Z_to_bv 64 q). set (E' := ext1 E v a).
  assert (Hag : env_agree v E E') by apply ext1_agree.
  destruct (fresh_ok_parts cs Hfresh) as (Fsr & Fkn & Fmaps & Fallow & Fbrk & Ffd & Fle).
  pose proof (cs_ok_agree E E' cs R FULL model Hag Hfresh HC) as HC'.
  assert (Hev : edenot E' e = edenot E e) by (symmetry; eapply (edenot_agree' v); [exact Hag | exact Hve]).
  assert (Hbv : edenot E' b = edenot E b) by (symmetry; eapply (edenot_agree' v); [exact Hag | exact Hvb]).
  assert (Hrv : edenot E' (reg cs r) = edenot E (reg cs r)).
  { symmetry. eapply (edenot_agree' v); [exact Hag|]. unfold reg. apply nth_sr_vars_lt; [exact Fsr | lia]. }
  assert (Hne : edenot E' (escale c (EVar v)) = edenot E e).
  { unfold escale. rewrite mkMd_denot. cbn [edenot]. unfold E'. rewrite ext1_at. unfold a.
    apply bv_eq. rewrite u_mul64. rewrite (u_small c) by lia. rewrite (u_small q) by lia. rewrite Z.mod_small by nia. lia. }
  assert (He_sem : edenot E e = alu64 ALU_SUB (edenot E (reg cs r)) (edenot E b)) by (unfold e, esub; apply mkAlu_denot).
  apply (Hk E' R FULL model); [split; [eapply env_agree_le; [exact Hag | exact Fle] | exact Hag] | | reflexivity].

  assert (HKf : know_ok SEGS E' (Mr E' cs model FULL)
            ((KRange (EVar v) ((lo + c - 1) / c) (hi / c) :: KRange (esub e (escale c (EVar v))) 0 0
               :: residue_fact (kn cs) e (escale c (EVar v)))
             ++ kn cs)).
  { apply Forall_app. split; [|exact (co_know _ _ _ _ _ HC')].
    constructor; [|constructor].
    - cbn [kentry_ok edenot]. unfold E' at 1 2. rewrite ext1_at. unfold a. rewrite u_small by lia.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
      split; nia.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
    - cbn [kentry_ok]. unfold esub. rewrite !mkAlu_denot, !Hne, !Hev.
      rewrite !u_sub64. rewrite Z.sub_diag, Z.mod_0_l by lia. lia.
    - eapply (residue_fact_sound E E' _ _ (kn cs) e); [exact HK | exact Hne |].
      intros e1 s1 Hd1. symmetry. eapply (edenot_agree' v); [exact Hag | exact (deand_vars v e e1 s1 Hd1 Hve)]. }
  destruct HC'; constructor; cbn [bump set_reg add_kn set_kn with_ss a_ss mk_ss s_regs s_log s_know kn a_maps a_totsz a_ylo a_eager a_vis a_abytes a_brk a_fd a_tidset]; try assumption.
  - apply regs_ok_respell; [exact co_regs0 | lia |].
    unfold eadd. rewrite mkAlu_denot, Hne, Hbv. fold (reg cs r). rewrite Hrv, He_sem.
    apply bv_eq. rewrite u_add64, u_sub64. pose proof (u64_range (edenot E (reg cs r))). pose proof (u64_range (edenot E b)).
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    rewrite Zplus_mod_idemp_r. replace (bv_unsigned (edenot E b) + (bv_unsigned (edenot E (reg cs r)) - bv_unsigned (edenot E b))) with (bv_unsigned (edenot E (reg cs r))) by lia.
    rewrite Z.mod_small by lia. reflexivity.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
  - reflexivity.
Qed.

Lemma find_disj_sound : forall E M k b1 b2 c1 o1 n1 c2 o2 n2,
  know_ok SEGS E M k -> find_disj k b1 b2 = Some (c1, o1, n1, c2, o2, n2) ->
  estart E (SA c1 o1) + elenZ E n1 <= estart E (SA c2 o2) \/ estart E (SA c2 o2) + elenZ E n2 <= estart E (SA c1 o1).
Proof using .
  intros E M k b1 b2 c1 o1 n1 c2 o2 n2 HK. induction k as [|K k IH]; intros H; [discriminate|].
  inversion HK as [|K' k' HKK HK']; subst.
  cbn [find_disj] in H.
  destruct K as [| | | | | | |[d1 p1] m1 [d2 p2] m2| |]; try exact (IH HK' H).
  destruct (expr_eqb d1 b1 && expr_eqb d2 b2)%bool.
  - injection H as <- <- <- <- <- <-. exact HKK.
  - destruct (expr_eqb d1 b2 && expr_eqb d2 b1)%bool; [|exact (IH HK' H)].
    injection H as <- <- <- <- <- <-. cbn [kentry_ok] in HKK. lia.
Qed.

Lemma disj_side_fact_sound : forall E M k cA oA nA cB oB K,
  know_ok SEGS E M k -> disj_side_fact k cA oA nA cB oB = Some K ->
  0 <= estart E (SA cA oA) -> estart E (SA cB oB) < 2 ^ 64 ->
  estart E (SA cA oA) + elenZ E nA <= estart E (SA cB oB) ->
  kentry_ok SEGS E M K.
Proof using .
  intros E M k cA oA nA cB oB K HK H HA HB Hle. unfold disj_side_fact in H.
  destruct (xlo2 k nA) as [n|] eqn:Hn; [|discriminate].
  destruct (base_range k cB) as [[blo bhi]|] eqn:Hbr; [|discriminate].
  destruct (Z.leb 0 n && Z.leb n (bhi + oB))%bool eqn:Ht; [|discriminate]. injection H as <-.
  apply andb_prop in Ht as [H0 H1]. apply Z.leb_le in H0. apply Z.leb_le in H1.
  pose proof (xlo2_sound E M k nA n HK Hn) as Ln. pose proof (base_range_sound SEGS E M k cB blo bhi HK Hbr) as [_ Bh].
  pose proof (u64_range (edenot E nA)) as RnA.
  cbn [kentry_ok]. unfold esub, eaddz. rewrite !mkAlu_denot, u_sub64, !u_add64. cbn [edenot]. rewrite !u_lit64.
  unfold estart, elenZ in *; cbn [a_base a_off] in *.
  pose proof (u64_range (edenot E cA)) as RA. pose proof (u64_range (edenot E cB)) as RB. unfold two64.
  set (uA := bv_unsigned (edenot E cA)) in *. set (uB := bv_unsigned (edenot E cB)) in *. set (uN := bv_unsigned (edenot E nA)) in *.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
  assert (E1 : (uB + oB mod 2 ^ 64) mod 2 ^ 64 = uB + oB).
  { rewrite Zplus_mod_idemp_r. apply Z.mod_small. lia. }
  assert (E2 : (uA + oA mod 2 ^ 64) mod 2 ^ 64 = uA + oA).
  { rewrite Zplus_mod_idemp_r. apply Z.mod_small. lia. }
  rewrite E1, E2. rewrite Z.mod_small by lia. lia.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma elit_of_eq : forall e a, elit_of e = Some a -> e = ELit a.
Proof using . intros e a H. destruct e; cbn in H; try discriminate. injection H as <-. reflexivity. Qed.
Lemma mul_var_eq : forall e c v, mul_var e = Some (c, v) -> e = EMd M_MUL (ELit c) (EVar v).
Proof using .
  intros e c v H. destruct e as [| |o a b|o a b|o a b|o a b| |]; cbn in H; try discriminate.
  destruct o; try discriminate. destruct a; try discriminate. destruct b; try discriminate. injection H as <- <-. reflexivity.
Qed.
Lemma uE_mul_var : forall E c v h, 0 < c -> bv_unsigned (edenot E (EVar v)) <= h -> c * h < two64 ->
  bv_unsigned (edenot E (EMd M_MUL (ELit c) (EVar v))) = c * bv_unsigned (edenot E (EVar v)).
Proof using .
  intros E c v h Hc Hh Hch. cbn [edenot]. rewrite u_mul64, u_lit64. pose proof (u64_range (edenot E (EVar v))) as R.
  cbn [edenot] in Hh, R |- *. unfold two64 in *.
  destruct (Z.eq_dec (bv_unsigned (ev E v)) 0) as [E0|E0].
  - rewrite E0, !Z.mul_0_r. reflexivity.
  - rewrite (Z.mod_small c) by nia. apply Z.mod_small. nia.
Qed.

Lemma direct_fact_sound : forall E M k cA oA nA cB oB,
  know_ok SEGS E M k ->
  estart E (SA cA oA) + elenZ E nA <= estart E (SA cB oB) ->
  know_ok SEGS E M (direct_fact k cA oA nA cB oB).
Proof using .
  intros E M k cA oA nA cB oB HK Hle. unfold direct_fact.
  destruct (xlo2 k nA) as [nlo|] eqn:Hn; [|constructor].
  pose proof (xlo2_sound E M k nA nlo HK Hn) as Ln.
  unfold estart, elenZ in Hle. cbn [a_base a_off] in Hle.
  destruct (elit_of cA) as [a|] eqn:HA; destruct (mul_var cB) as [[c v]|] eqn:HB.
  - destruct (xhi k (EVar v)) as [h|] eqn:Hh; [|constructor].
    destruct (Z.ltb 0 c && Z.leb 0 a && Z.ltb a two64 && Z.ltb (c * h) two64)%bool eqn:Ht; [|constructor].
    apply andb_prop in Ht as [Ht H4]. apply andb_prop in Ht as [Ht H3]. apply andb_prop in Ht as [H1 H2].
    apply Z.ltb_lt in H1. apply Z.leb_le in H2. apply Z.ltb_lt in H3. apply Z.ltb_lt in H4.
    apply elit_of_eq in HA. apply mul_var_eq in HB. subst cA cB.
    pose proof (xhi_sound SEGS E M k (EVar v) h HK Hh) as Hv.
    rewrite (uE_mul_var E c v h H1 Hv H4) in Hle. cbn [edenot] in Hle. rewrite u_lit64, Z.mod_small in Hle by (unfold two64 in *; lia).
    constructor; [|constructor]. cbn [kentry_ok]. split; [|exact Hv].
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    cbn [edenot] in *. nia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
  - destruct (elit_of cB) as [b|] eqn:HB2; [|constructor]. destruct (mul_var cA) as [[c v]|] eqn:HA2; [|constructor].
    apply elit_of_eq in HA. subst cA. discriminate.
  - destruct (elit_of cB) as [b|] eqn:HB2; [|constructor]. apply mul_var_eq in HB. subst cB. discriminate.
  - destruct (elit_of cB) as [b|] eqn:HB2; [|constructor]. destruct (mul_var cA) as [[c v]|] eqn:HA2; [|constructor].
    destruct (xlo k (EVar v)) as [l|] eqn:Hl; [|constructor]. destruct (xhi k (EVar v)) as [h|] eqn:Hh; [|constructor].
    destruct (Z.ltb 0 c && Z.leb 0 b && Z.ltb b two64 && Z.ltb (c * h) two64)%bool eqn:Ht; [|constructor].
    apply andb_prop in Ht as [Ht H4]. apply andb_prop in Ht as [Ht H3]. apply andb_prop in Ht as [H1 H2].
    apply Z.ltb_lt in H1. apply Z.leb_le in H2. apply Z.ltb_lt in H3. apply Z.ltb_lt in H4.
    apply elit_of_eq in HB2. apply mul_var_eq in HA2. subst cA cB.
    pose proof (xlo_sound SEGS E M k (EVar v) l HK Hl) as Hvl. pose proof (xhi_sound SEGS E M k (EVar v) h HK Hh) as Hvh.
    rewrite (uE_mul_var E c v h H1 Hvh H4) in Hle. cbn [edenot] in Hle. rewrite u_lit64, Z.mod_small in Hle by (unfold two64 in *; lia).
    pose proof (u64_range (edenot E nA)) as RnA.
    constructor; [|constructor]. cbn [kentry_ok]. split; [exact Hvl|].
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    cbn [edenot] in *. nia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma casedisj_sound : forall cs b1 b2 csa csb E R FULL model,
  cs_ok E cs R FULL model -> node_casedisj cs b1 b2 = Some (csa, csb) ->
  (cs_ok E csa R FULL model /\ pc csa = pc cs) \/ (cs_ok E csb R FULL model /\ pc csb = pc cs).
Proof using .
  intros cs b1 b2 csa csb E R FULL model HC H. unfold node_casedisj in H.
  pose proof (co_know _ _ _ _ _ HC) as HK.
  destruct (find_disj (kn cs) b1 b2) as [[[[[[c1 o1] n1] c2] o2] n2]|] eqn:Hf; [|discriminate].
  destruct (flat_x (kn cs) c1 o1 n1) eqn:F1; [|discriminate].
  destruct (flat_x (kn cs) c2 o2 n2) eqn:F2; [|cbn in H; discriminate].
  destruct (disj_side_fact (kn cs) c1 o1 n1 c2 o2) as [K1|] eqn:D1; [|discriminate].
  destruct (disj_side_fact (kn cs) c2 o2 n2 c1 o1) as [K2|] eqn:D2; [|discriminate].
  injection H as <- <-.
  pose proof (flat_x_sound E _ (kn cs) c1 o1 n1 HK F1) as (A1 & A2 & A3).
  pose proof (flat_x_sound E _ (kn cs) c2 o2 n2 HK F2) as (B1 & B2 & B3).
  unfold elenZ in *.
  destruct (find_disj_sound E _ (kn cs) b1 b2 c1 o1 n1 c2 o2 n2 HK Hf) as [Hd|Hd].
  - left. split; [|reflexivity]. unfold add_kn. apply cs_ok_set_kn; [exact HC|]. apply Forall_app; split; [|exact HK].
    unfold casedisj_facts. destruct (direct_fact (kn cs) c1 o1 n1 c2 o2) as [|K0 r0] eqn:Hdf.
    + constructor; [|constructor].
      eapply disj_side_fact_sound; [exact HK | exact D1 | lia | unfold elenZ in *; lia | exact Hd].
    + rewrite <- Hdf. apply direct_fact_sound; [exact HK | exact Hd].
  - right. split; [|reflexivity]. unfold add_kn. apply cs_ok_set_kn; [exact HC|]. apply Forall_app; split; [|exact HK].
    unfold casedisj_facts. destruct (direct_fact (kn cs) c2 o2 n2 c1 o1) as [|K0 r0] eqn:Hdf.
    + constructor; [|constructor].
      eapply disj_side_fact_sound; [exact HK | exact D2 | lia | unfold elenZ in *; lia | exact Hd].
    + rewrite <- Hdf. apply direct_fact_sound; [exact HK | exact Hd].
Qed.

Lemma casedisj_nxt : forall cs b1 b2 csa csb, node_casedisj cs b1 b2 = Some (csa, csb) -> nxt csa = nxt cs /\ nxt csb = nxt cs.
Proof using .
  intros cs b1 b2 csa csb H. unfold node_casedisj in H.
  destruct (find_disj (kn cs) b1 b2) as [[[[[[c1 o1] n1] c2] o2] n2]|]; [|discriminate].
  destruct (flat_x (kn cs) c1 o1 n1); [|discriminate].
  destruct (flat_x (kn cs) c2 o2 n2); [|cbn in H; discriminate].
  destruct (disj_side_fact (kn cs) c1 o1 n1 c2 o2) as [K1|]; [|discriminate].
  destruct (disj_side_fact (kn cs) c2 o2 n2 c1 o1) as [K2|]; [|discriminate].
  injection H as <- <-. split; reflexivity.
Qed.

Lemma shadow_of_val : forall E M k b n sb sk sn,
  know_ok SEGS E M k -> shadow_of A k b n = (sb, sk, sn) ->
  flat_x k sb sk sn = true ->
  estart E (SA sb sk) = (bv_unsigned (edenot E b) / 8 + shadow_off A) mod 2 ^ 64
  /\ elenZ E sn = bv_unsigned (edenot E n) / 8.
Proof using SHADOW_ok.
  intros E M k b n sb sk sn HK Hs Hf. unfold shadow_of in Hs.
  destruct (split_lit (eadd (mkSrl k b 3) (ELit (shadow_off A)))) as [sb' sk'] eqn:Hsp. injection Hs as E1 E2 E3. subst sb' sk'. rewrite <- E3 in *.
  pose proof (flat_x_sound E _ k sb sk (mkSrl k n 3) HK Hf) as (F1 & F2 & F3).
  pose proof (split_lit_denot E _ sb sk Hsp) as Hd.
  assert (S3 : forall x, bv_unsigned (edenot E (mkSrl k x 3)) = bv_unsigned (edenot E x) / 8).
  { intros x. rewrite (mkSrl_denot SEGS E _ k x 3 (Z_to_bv 64 3) HK) by reflexivity.
    rewrite u_srl64. rewrite u64_lit by lia. reflexivity. }
  split.
  - unfold eadd in Hd. rewrite mkAlu_denot in Hd. apply (f_equal bv_unsigned) in Hd.
    rewrite u_add64, S3 in Hd. cbn [edenot] in Hd. rewrite (u64_lit (shadow_off A)) in Hd by (pose proof SHADOW_ok as SO; unfold shadow_ok in SO; lia).
    rewrite Z_to_bv_unsigned in Hd. unfold bv_wrap, bv_modulus in Hd. change (2 ^ Z.of_N 64) with (2 ^ 64) in Hd.
    unfold estart; cbn [a_base a_off].
    pose proof (u64_range (edenot E (mkSrl k n 3))). unfold elenZ, estart in *; cbn [a_base a_off] in *.
    unfold two64 in *. rewrite (Z.mod_small (bv_unsigned (edenot E sb) + sk)) in Hd by lia.
    rewrite <- Hd. reflexivity.
  - unfold elenZ. apply S3.
Qed.

Lemma shdisj_sound : forall cs b1 n1 b2 n2 cs' E R FULL model,
  cs_ok E cs R FULL model -> node_shdisj A cs b1 n1 b2 n2 = Some cs' -> cs_ok E cs' R FULL model /\ pc cs' = pc cs.
Proof using SHADOW_ok.
  ltac2:(KReplay.run1z (kr_t_AsanPlanSound ()) [] "#,<|p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g01K2S10g001DS11Q!s%,0g0000g02;cg009RS12g00XNS13g00:0S14g00:US15O1O1S16O1g01[VS17Q12Q14!s%4!sO&8O1S19O1!s4%:O1S1;O1S1<O2Q1<g01bJS1=Q!sm&!sO&pB1!t]%<Og02=ES1>f3f9f2f1f0O5g004NS1?Q1=Q10O1g02>dS1@p,1Af:f9f8f7f6O6g01g9S1AQ10f5O2O3g00@9S1B!s_'Q!sZ&;!s\'O6!sA,!t,+f0Q!sj%7O2O3i201opB0120f0g02@;!si3S1Cg02AV!s>3O6!s{-Q1C!s|&6!th%2C0f6f<f5f4f3f2!u4$dCp,4SEGSf6g02DOS1D!sJ$3f4O4g02EiS1Ef<O1!s4$G7S1Ff<O1g004hS1GQ1!s1$0S1HO2S1Ig00IoS1JQ1If0O2S1K!t_$IQ1Ff=O1f0O3Q!s\$Q1H!s@,?!s@'!u2-!sK+!v@&!s95Q1Ff@!sQ&I!sA$!wr+HOS1Lp,1AQ1EfEO1fDfCO4!s{;!sc/Q!s^,IO1fFfE!s^8g00JIS1M!tB,0UDS1NQ!s%=g00X1S1Og00=iS1PQ13!{%+Qg02IdS1RQ1EfMO1fLO2O2Q1OQ1QQ!s<,KO2!s>8J!s>:I!s>%g02K9S1S!s=';f:fKO4O2Q!s:,9f8fI!s:25f4f6!s:21f0f2O4!s{$LKS1T!u$+fKO3O2Q!s8,JfIO3!sO$MaS1U!tL0!t>&7O2!za%g02O>S1VfMg00[hS1Wg01blS1Xg02PPS1Yg01i6S1Zf5f4O2S1[f6Q1Z!}d$2S1\f2O4g00A0S1]Q1XO1O3S1^!ut%0b3S1_!wn$n010!s#$20000i211pi223sb2i233sk2n2001121000121122123i241xi253sn!sF'4!sF'1125i263sb1i273sk1!sh36127i283sn1!sc68i292c2i2:2o!t'4912:i2;2c1i2<2o!sf4;12<!~A&<!#4'%79S1`Q1>f<f=!~x%O5!|f$Hg02QgS1af=O1Q1afBO1O3O2i2=1HpB112=i2>2S1!s2$>f1!}[3B!{L$6YS1b!sA%!wB$4S1c!}pAQ1FfAO!|x@FO1fEfD!}XTJO1fGfF!s^:!}S+Q!}N@!|D0NO1fM!|Z4N!}H'!s>6K!s>:!}J+S!s8'<f;fL!|]-N!},&J!s:2!},3N!},/!|n&!tv$fL!}$-!tZ$fJ!s8%U!tB0!t4&!|{+Q1VfNQ!|+%Q!|#8!{l7!{`7!{R7!{K7!{?7!zw&?O2O3!yv&!xW$!#9$,C!#9$;E!#9$K!yQ:K!#4O%!z1SO!#5A%!z1mSO1fR!yY4SO1fQ!yq6SO1fP!s>:O!z10SO1fAf@fQ!ya-S!z1&O!s:2!z13S!z16!tv$fQ!z1-!tZ$fO!z1-!tB+!t4&!z10S!z1~!z1PD!z1%`Q1>fDfEfCfBfA!#5}&Q1afE!#5x$J!#5x$!#5s&?2S!s2%?!#5s4HO1Q!#5_6!y\:L!}c&!z<SP!~U&!z<mTO1fS!yd4T!zR'!s>6Q!s>:P!z<0TO1fBfAfR!yl-TO1f:f9fP!s:2!z<3T!z<6!tv$fR!z<-!tZ$fP!z<-!tB+!t4&!z<0T!z<~!z<5!z$&G!z$%!x-+M!#3D/IQ11O2S1dQ1JQ1d!#@X$e!yY$d!s[-!#8:&4!#5b'!y4%!sM2PO1fOfN!sM'!zF=f!#6&RU!~X&!z4mYO1fX!y\4YO1fW!yt6YO1fV!s>:U!z40Y!#>O$fW!yd-YO1f?f>fU!s:2!z43Y!z46!tv$fW!z4-!tZ$fU!z4-!tB+!t4&!z40Y!z4~!z4<L!#56,LfMfKfJfI!#56-M!#56$R!#560@2H!#D'$@f!#<x$!x[+!z'5!}E'4Q1b!yN%!#D<&f!#=+A2!z$?WO1fTfS!z$n[O1fZ!yP4[O1fY!yh6[!zV'!s>6W!z$0[O1fIfHfY!yX-[!#;D%W!s:25f4f7!s:2!z$3!tv$fY!z$-[!z:/U!tB0!t4&!z$0[Q1WQ1XQ1YQ1[f7Q!#M%$Q!#L|'!zDy!z0&P!z0-PfQfOfNfM!z0/Q!z0%V!z0/!z&%i2A1e!s1$Af0!z/=W!}-&!z/,Q!#KN'2f1O4!z<%g!#<qKXO1fUfT!z%n\O1f[!yQ4\!z?'!s>6Y!s>:X!z%0\!#F%$fZ!yY-\!#;1%X!s:27f6f5!s:2!z%3!tv$fZ!z%-!tZ$fX!z%-!tB+!t4&!z%0\!z%-Zf7f6O2S1hf5!z2v!yv&S!#<61Y!x|,dQ!#;y5ZO1fWfV!#;yB!un'!#;yZ!y<WaO1f`!xd4aO1f_!x|6aO1f^!s>:]!y<0a!#>=$f_!xl-a!#:9%]!s:2<f;f:!s:2!y<3!tv$f_!y<-!tZ$f]!y<-!tB+!t4&!y<0a!y<0<f;O2S1if:!y<}X!#44,XfYfW!y:$!#44,Y!#44$^!#;>0B2H!s2%B!#;>D`O1f]f\O4Q!#;/F!y6WcO1fb!x^4cO1fa!xv6c!yd'!s>6_!y60c!#GU$fa!xf-c!#9G%_!s:2>f=f<!s:21f0f3!y6-!tv$fa!y6-c!yH/U!tB0!t4&!y60c!y60>f=O2f<Q1\f3!y3]!xw&\!xw-\f]f[fZfY!xw/]!xw%b!#:,3B!#:$D!u]'4Q!#9d3!x^WdO1fc!x-4d!xt'!s>6a!s>:`!x^0d!#I'$fb!x6-d!#7|%`!s:2?!wE$!s:13!#<E$!xL+!tv$fb!x^-!tZ$f`!x^-!tB+!t4&!x^0d!x^0?f>O2f=Q1Zf3f2O!t:$!xdG!xP&_!xP%!w+LeO1fd!vT4e!wB'!s>6b!s>:a!w+0e!#G-$fc!v\-e!#U3$!|x0eO1f@!uk$!s:1!#q?$!w+,!tv$fc!w+-e!|v/U!tB0!t4&!w+$MQ1JQ1M!#PR$j!zT$M!v>NfO1fe!uf4f!vT'!s>6c!s>:b!v>0f!#IG$fd!un-f!#Rc$!zX0f!#Ga%?!s:25f4!#3|/!tv$fd!v>-f!zV/U!tB0!t4&7O2!#=v$M!v5ThO1fg!u]4hO1ff!uu6h!vc'!s>6d!v50h!#@N$ff!ue-hO1fNfM!vI0hO1!#]4%!s:1!#Cm,T!tv+ff!v5-h!vG/U!tB0!t4&!v5+!#4o6f1!}o,i!}o0DfCO2fBQ1Zf8f7O2f6!}o1S1kO2S1l!}u@dO2S1m!#7J'dfefc!{L$!#7J,e!#7J$j!s}'n!#=F&C2Hc!s2$Cf1!x@Tg!x&'!s<4!x$7g!{g:g!{g/S!s8'UfTfe!wp-g!#ZW$!~{0g!#I/%@!s:26f5f4!x@-!tv$fe!x@-g!~y/U!tB0!t4&7O2S1og00JiS1p!xI2!x<'h!x<0CfBO2fAQ1hf5!#7#4!wr$cO2S1qO3g00?\!sv,0!s1,=!s4$0f!$$<$S5g02TFg02UWg02VjS1r!x4$1g02X:Q!s4-YOS1s!t[$!ta-EfDO2fCQ1Zf9f8O2f7!tg/S1tQ1E!y+%g02Yl!sv+O4g02[Afj!t%$\S!s/&]f!s/&_7!s/%1No!s8&`J!s/&a]!s/&c1!s/&dB!s/&eR!t+$;i2D1an1011!{-$21012D01pB012AQ1lQ1mf0!$&]%0Q1kfd!wF&!w;$jQ1tO2feO3Q1B!s:&k!ul0FfEO2S1ufDQ1Zf:f9O2f8!wX1!s^$!|>$ff0fe!x{$!|>-!wQ$afl!sS%i2E3cs'!tn$Eg018`S1v!|3KkO1fj!{[4kO1fi!{s6kO1fh!s>:g!|30k!#N-$fi!{c-k!#DR%g!s:2F!#x`$!s:0:!y$$!|3,!tv$fi!|3-!tZ$fg!#38$w!|6&!tE+!t7&7S1xf3!#4+%!#3F$wQ!|?+MQ1x!s4$O2!sG-!vWIlO1fk!v#4l!vm'!s>6i!s>:h!vW0l!#[d$fj!v/-l!#BK%h!s:2G!$-3$!s:0!#~G$!vW,!tv$fj!vW-!tZ$fh!s8%!v%-U!tM0!t?&7!sI&!zK$gQ1Vfm!{30HfGO2fFQ1if:!#8l2yfffefd!zx-Q1y!zy%m!sJ%f0!w;QnO1fm!vc4nO1fl!v{6n!wi'!s>6j!w;0nO1f\f[fl!vk-n!#?B%j!s:2I!uj$!s:1=f<f;!w;-!tv$fl!w;-n!wM/!w;3o!#Py$fmfUfTfk!w;+v!v3HpO1fo!u[4pO1fn!us6p!va'!s>6l!v30p!#U[$fn!uc-p!#?@%l!s:2!#hF$!s:1!#K1,T!tv+fn!y2%z!s;-!vH$S1{f1!}_0z!vG0{!}_M!uL-qO1fp!ub4q!vP'!s>6n!s>:m!v:0qO1f_f^fo!uj-q!#\x$fm!s:2L!#xN$!s:0!#J?,T!tv+fo!y54!sC+nfmO3!}B/lQ1Vfr!}B0MfLO2fKQ1ZfAf@O2f?!}H3|fkfjfi!}H0|!}H%r!}HK!v6-sO1fr!vL4sO1fq!vd6s!wR'!s>6o!v|0s!#P}$fq!vT-s!#8$%o!s:2N!#v/$!s:0!#BT,T!tv+fq!v|9tO1fqfp!v|+v!unEuO1ft!u>4uO1fs!uV6u!vD'!s>6q!un0u!#LO$fs!uF-u!#fA$!v&0u!$&l$fN!s:2DfCfBO4O2S1}!uT&!ty$fsO3S1~!|n2}!v&0~!|nJ!u7-vO1fu!uM4v!v;'!s>6s!s>:r!u}0v!#F}$ft!uU-v!#7H%r!s:2QfP!$-a/v!$8n$fC!s:%!x[3!u%$ft!|Y1qQ1Vfw!|Y0RfQO2fPQ1u!$9b$!|S-20fpfofn!|S/2!#Bp%w!|SH!us-xO1fw!v14xO1fv!vI6x!w7'!s>6t!va0x!#Jr$fv!v9-x!#7v%t!s:2S!#~0$!s:0!#?@,!va3yO1fxfw!|>A!tk-zO1fy!u%4zO1fx!uA6z!v/'!s>6v!uY0z!#D-$fx!u1-z!#`?$!um0z!#MQ%S!|#$21!s=-!#=a%S22!|%121!um/22!|%G!tz-{O1fz!u84{!u~'!s>6x!s>:w!uh0{!#C?$fy!uT-{!#6%%w!s:2V!#uH$!x/2!sE+JfIfHO4!{l/vQ1Vf|!{l0WfVO2fUQ1ZfKfJO2!$;K$!{r/3fuftfs!{r03!{r%|!{rE!ud-}O1f|!uz4}O1f{!v:6}!w$'!s>6y!vR0}!#BV$f{!v>-}!#6e%y!s:2X!#sO$!vR7~!#U6%K!vR+v!uD>p+01@O1f~!to3!s?'}!u25!sA'|!sA={!uP/!s;'mflf}!u?,!s='efd!uj%S24!s@1Z!#u^$S25!{[24!{[05!{[D!to1AO1!t0%!u36A!v&'!sA9}!sA=|!ui3A!#AB$f~!ui1A!#5F%|!x,8!sH'!#m3$!{\0{Q1Vp+01B!{_0\f[O2fZQ1ZfPfOO2fN!{_36fzfyfx!{_06!{_$!st$!{bB!u_1C!vY%B!u{7!sB&A!vA9C!w;-!sD8!w=,S!s;-pfo!s{%4!s@3hfg!vy'!vb6D!#98%\!{l;!tN1E!tl%D!tj7!sB&C!u09E!v0-!sD<A!uQ3E!#Cm$!s~%!{a$7!sC1jfi!un&S28!{d27!{d08!{dA!t^1F!t^%E!tz7F!uz-!sD<C!sD@B!u^3FO1fsfr!s~%!wr;F!#5O$!sg%!{Y/!ux$!{\&G!{\0af`O2f_Q1ZfUfTO2!$6\$!{\/9p+01@f~f}!{_09!{_+G!{_?!uT1H!uT%G!up7!sB&F!v69H!w6-!sD<D!vT3H!#D%$!s~%!vT;I!#3e$!t,%!{K7!t:1J!t:%I!tV7!sB&H!tt9J!ut-!sD<!uv&S2:!tp,JO1fwfv!t%%4S2;!{-2:!{-0;!{->!tA1K!tA%J!t]7K!u]-!sD<H!sD@!u_+!w;6K!#E$$!t1%!zi3F!zi&L!zi0ffeO2fdQ1ZfZfYO2fX!zi3<p+0!t,%Dp!|q$!zo/<!zo+L!zo<!u=1M!u=%L!uY7!sB&K!uw9M!vw-!sD<I!v=>NO1f{fz!tM%!zR4!su1O!su%N!t97!sB&M!tW9O!uW-O2S2=!sG:!u\$S2>!z52=!z50>!z5;!sy1P!sy%O!t^7P!u@-!sD<M!vU6!sO8L!sM-!yp'K!yp&Q!yp0kfjO2fiQ1Zf_f^O2f]!yp3?p+01Jp+01Ip!{^$!yp/?!yp+Q!yp9!tm1R!tm%Q!uZ7!sB&P!ux9R!vZ-!ux@S!w'0!yS-!sM1T!sM%S!t:7!sB&!$U=%S2@!sG:!u=$S2A!y22@!y20A!y28!sv1U!sv%T!t[7U!tw-!uo@U!u+-!xi2P!xi&V!xi0pfoO2fnQ1ZfdfcO2fb!xi3B!vh$p+01Np!z=$!xi/B!xi+V!xi6!tj1W!tj%V!uW7!sB&U!uWDX!sO-!xH,!sJ1Y!sJ%X!w`%C!sE:W!sE%D!x#2C!x#0D!x#5!ss1Z!ss%Y!u,BZ!ta-!w^2U!w^&!$Kh-ZfuftO2fsQ1ZfifhO2fg!w^3!zC%p+01Sp!xa$!w^/E!w^+[!w^3!tg1\!tg%[!u6B]!sM5H!s%$!v5,!$sr$!sC$g007TS2Ff2f1O2!%#2$S2GQ2F!sK'!sZ'!sG$!sZ$S2H!sO%Q2HQ2F!$5M$!%#m&19c!s`%f!$rC$!$&Q$!#zJ$000i2F1mpB012Fi2G1n!s1$GS2I!tt&2GpB112F!s+$GS2Jf0!uT0_!uT%^O2S2Kf2O3Q2FQ1QQ2KO2Q2IQ!sW4a!sW%_O2S2Lf3!sW,L!sW:c!sW%`O2S2Mf:!sW,M!sW:e!sW%aO2S2NfA!sW,NO2g00@U!yT&`!yT&f!yT/p+01Ap!#M;$f~Q1ZftfsO2frO4S2O!$#T,2PO2S2Q!uB$!ux$!xZ%5S2R!yc-Q!yc+fO!$#~$ff!tJ$!s9$!sc2Q!$%%$2P!u?&!sY$p+01\g02hJQ1Xg022GS2S!%&8%!u<&D!sx1]!sx$O4O3Q2O!sq,Q11!$?[&!#`&%p+01h!$B_$O!#`,$S2Tg02hkS2U!sF&iO1f!zw$=Q1HO1Q1J!s1'f0O2S2V!sw$!sC&!s\+jO1f3!$2d&=!v'$!sL6lO1f5!$32,M!s%'!sX%Mf1!s1+!s[,nO1f6O2S2WQ1Og00TgS2X!{H%g00=LS2YQ1P!%1<,2ZQ!%%I%!s%%6O1S2[!sA%\O1S2]O2S2^O2g01C=S2_!$'R$4!$'R&F00Q2_i2H1h!s@2H00Q1pg02j=S2`!tn&mO1!yf$I!$VD'g00>GQ2^O1S2ag0080S2!#8y&IO1S2cO3S2d!s\2f6Q2bO4S2e!s?35!s?&fQ2cO3O3O3!$5`/!#bk%2FQ2Xg008hS2gQ1;g00;:S2h!xc$f7O2O2Q!s?$Q!s:'6!#98%2^O2i2I2Hs!~S$Ii2J2Xh!s2$Jf1!x;;m!w^%Q1AQ1H!y2%i!xF:Q!x&$Q2Xf2f0!t?&Q!w>81pQ!vw+nO1Q!vD57!v'$!s<&2e!v1A!tz'oO1f7O2S2j!u>,!{/820O1f8!za%S2k!{2=22O1f:!{2B!ui$7!uiM23!ui8<!xn&l!s?3;!s?&m!u|&S2n!y2>!xl0nf=!#=j$o!s=2<!s=%p!u&&!y$'K2Xm!s2$K!y$<23O1f;O2Q!xv5!v#&1!v#'!uj/4!uj8=!xU0l!xU@!t,%8f!{2'!tA$!$F7'!sC$9f3!sC&!$CF1!sD$;f5!sD0!u1,f1!tz09!tz8B!tz/!s<+A!wc&q!wc+r!wcJ24fC!wL%s!s=2B!s=%t!wc2L3Hh!wd%L!$@V+!uP$:f4!sR&S2u!#@B/p!tK&!#<>%2Xf=!|1%vQ2^!#=n&!s3$O2g02kSS2w!#9|+25!#9|$25p+02;!{w$!xq%4!vI&;O1fDf>!z&'8!su$!uC-5fD!uC%xf>O2Q!t'06!t'&6p+02<!s~$!y@%!t''<!t'$9!~9$f8!t'56!t''yf9O2g00YdS2zQ2ZQ!#8K${g00ZLS2|Q2bQ2ZO2S2}!sj$b!sG$Q!s?&^!#B4&!#Bu&~!sK'ZO2S30g00ZhS31g00[DS32!t/%f1O3pB!#BJ$M2HapB012MS33Q30Q31!si'^O2S34!t-+!sI$5!#DY&!s%%Wg00APS36g00\HS37g00]4S38!#9[$]]S39!s1%^FS3:Q!s%$g00^eS3;O1O1S3<O1S3=O2S3>Q!s^$Q!sY$Q3<O2S3?!s:1:Q!s]$2S3@!s9';O2S3A!}2%g00_DS3BO2Q1]Q36!#@o$0B<S3C!s5$g00`0S3D!s`$!s+,g00`NS3EQ1Hf4O2S3Ff4g00B\S3GQ1HO1O4f2Q!s2,1!sc'!s8%f4Q!sb%3O2O4O4g00C:S3H!sC$g00`lS3Ig00D<S3J!s;'DgS3Kg00EFS3LQ3Lg00EfS3Mg00CXS3NQ!sQ&Q3KQ!sG$Q!sB$FFS3O!u%%aPS3P!wM$!#?@%2S3Qg00GTS3RQ!sA&9O2S3S!tb$H;S3TO7Q1_Q3LO1Q3I!t27Q!tI9Q!tD$!s|'5O2S3UQ!t5,3!%C$,3VO2S3WO4Q!t=cg00bUS3X!tH$WQ3SO3Q3Rg00m@S3Y!sG%G1S3ZQ1H!{Y&[Q12Q2\O1O3S3\!tR4!uR@!t6%UQ3QO3S3]!uU$!si'S3^O8O8O8g00H[!sl,MO2S3_g00I=f0f2!$W@$Q1p!#M-&g00KIf0f!#N%&dg00L!|T$2bf1O3O4S3`i2N4__ffpB212Ni2O8__varmap!s8$Oi2P5__wit!s5$Pi2Q4__x!$H_$Qi2R4__x2!s4$Ri2S4__x3!s4$Si2T4__x4!s4$TQ!}r/2Ff1f3O2S3aQ3a!#82$f4!#9^'!s7&3!#7E'!#3n-!~r-Q!s+$R!s+$S!s+$Tf0f=fC!#5E/:fHO2O2S3b!s=2I!s=%cf3!tJ$7i2U7__arith!ub$Ui2V6__sat3!s6$Vi2W!s6%4!s6$Wi2X2H0!s2$X!s+$=!s+$L!s2'012I!s+$L!#9N%2uQ2_!#Uj+!#<#&8!#<#-2q!#;r2@!#<0$!#={&!#Rw%2m1S3d!#8f,3!#8f%3p+029p+020p+021!#8f'!#=6%2rp+01lf0O8Q2Fg02nSS3e!sh%2rO2Q!s3+!$`W%BQ1<!#<S&Q2aO2!s6$!#=-$XQ2xQ2bO2!s4'!#:c/C!#Gh$b!s'&O2S3f!sO/!#D'$!sE'S3gO2i2Y1b!vS$Yf0g01=Y!sw$^O2S3hg02onS3i!tY&^O2O6!tX-s!tX0t!tG/!tm03hO2S3j!tH/k!u_&HQ3j!z`%!uG66fE!uG-!sE%y!uU1l!s>%f0!s~&m!s-&nO2i2Z1z!uP$Zf0g00<OS3oQ2^g00V?S3pO2S3qg01@EQ2^O1S3r!uS%!vQ+3q!u$/s!u$,q!u$<7fF!u$4!sE0E!wh3Q3nO2!tt'!tl%N0S3tQ2^Q3pQ2{Q2~Q33Q35Q!#>r$1PQ1:O1S3uO2S3vQ!#>j'3uO!#>j'YQ2Z!s7$S3w!#>u13x!#>8%!#>`$3u!#>`+!#>Z&y!#>Z/3wO2S3z!#>Z0{g00Y3S3|!tv%O2Q34!sV'pO2!s1'q!tK1!#=@&Q!#=9%!#<C&Q!#<-+LnS3}!#:JU!#8e$!wp$~!#7s/!s^B\g00nmS40Q3Y!s7$[Q1;O3S41!sf&O7Q3_Q3`!#7V$!#7J$!#7A$Q1`!ul$!uz%wO2O2f!#4L$U!#4n$!#4d&[!#4t$5!s6$[i2\!s6%6!s6$\i2]!s6%7!s6$]!s}1pO2O2eO3S4!}2&!{Y'Q2^!z]-43O2!yC0!#8J%!w63!#@Y$EQ1Hf2O2S44f!wK+O4!wM'!#>lXXQ!#<F/~O3!s:1Q!s:&~O3O3!wi$!sD/\!sD-!#=_2^O8!wJ;!#;]$!#;U$S4!um'!}R%3m!~{&1!}#0!vI%F!s?$!u{%6!#;;0!#;/'S47f0Q3bQ3cf3O3!xI7^1!#:$$^!s+7!#:-+n0112Y0102010!%#x$2!sL$Li2_2b!yL%_!sX-K!s+$F!$^;$!#R<51O1f9O2S48Q1_!x,%!#;,32!#;,/m!#;,2:Q!#;,,S49!#;0%Q!#;'-1m!#`n%m!#;0&1jp+01k!#;''!#U{%2np+01f!#;'%!#:q$1mQ2n!#:~&1m!#:~51n!#:~5!#UW,of>!#6M=1o!#V5$!#8`/4:Q3g!#6P%Yf0Q3hQ3i!t9&!#:^2o!t#0p!sn1;Q!#:CH!%TX$!#8A;0!u90!t&&<!#8D,S4=f0Q3qQ!#9v&4:Q!#9cH1f@!su%>!tK;1!tj%S4?!{h0!#9i1Q!#3a&4<Q!#3N345Q!{l$2tQ2s!{l9!{gFK!$h0&1021112Z!{k0K!s+$0!sV-J!s+$H!{e;1kO1f4O2!{b<1l!{b0f!{b34Q!#Ci4!#b'05!#hD,!#`+1W!#h#,2k!wb'!zV-kf:!w=%@!s=29!s=%AO!#Y$,!#]Y448!#]K$!}?0l!}?&lp!#X+%1!{<$jO4S4B!~O149p+01ef5!}B/lQ49!}B+l!}B7m!}B/4;!|U:m!|U5!uY-m!#`@$!}g;mf;!{s5C!|w84:!ze1!|//;!|/2!|P$!{-/:!{->!|,-3fA!t]%!s:0BO2O2!{PV!#7Y:j!zd-!xA0j!xA&jp!#JZ%1gp+01h!#6Z'0!#`o79Q!#`o68!{8/S4!t#$cf3!xq/jQ4D!xq+j!xq7k!#75@l!x,0!sE6:!xL5E!y^:k!y^44@!t#/4A!#4a0!y97C!y9=E!#6B74;!#5R<C!yJ=4?Q4>!y$W!#5L6O1!#5J:!#5z?J!sV4G!vs%!#vW%2T!#475cf2!{G31cf1O!#px+!#A',!#|Y$Yf!zH$fp+01ef\!#ku7!#yH%!t$3!s=$e!t'-f1!s8$p+01dfb!sq8b!sZ+!s=5d!sq-g031MS4F!u8$!|F&cp!#5\&`!tM$!|F'1i!$+V%p+0!#|R$!|f$\fJO8Q1`!tT$bg01g[S4G!sw&Z!sW,O2S4HO2S4IO2!sU'XQ4I!vd1!s}$!{I%JO2Q3wO!#N;&4!$;C'!t9&Q!t4%d!t4&X!t9$O2S4KO2S4L!t40L!t40dp!~n$!t4$M!t42!%qD$!#|{/e!v7&!w8$kp!vf'cO4!$#D+!v`$EO2p+01DQ1ZfyfxO2fwO4O4f0!u#0f!sY&!s'$YO2S4N!uN/X!sM&g!sM&[!sR$O2S4O!x<2!wE$k!u=%P!u=2P!sy7h!sy&\!s~$O2S4Q!sy2!#3w$!sy%R!sy2R!v63i!v6&!yB$op!{E'g!v6/!$;%$!v6%HQ1Zf}f|O2f{!v6-!tl'j!sY&!$&R%2S4S!tl2jp+01!$pj&!ti-!sJ/!wf$!$lx&!{?%lQ!#=a-p!yB+!st$p!}G$X!{%-!t]&lQ!y_%T!vf0T!#7A0!t_+S4U!vM2U!zm9m!u\&Yp!$6P'4V!t10V!t10m!uF+S4W!t12W!zj5n!wZ&np+024p!v/'l!wZ/!$9r$!wZ%M!s:&Cp!$P3$p!$U%%!zs3oQ4O!yi620Q!yZ3!#`=$!$={$4X!u$2X!sj71!tR&]p+01\O2S4Y!sy21p+023!sy%Z!sy2Z!uy222!#aw%2p+028p!zZ&20!uy/!$80%!ue$Q!s:&!u^$F!s:%E!z^523!sN&!$1R$O!#6Z1!#c6$5!z[@!wW$2!$&p%g00NSS4[!sA&5p+029O2S4\O1!yK,!sd%4!v4$!#tc%4]!#Xd%Q!sc+6!ua$O2S4^!sc6^O2S4_!sc&_!sc&g0331S4`p+027p!#w%%!yC%!|u$i!#=I/3vQ3xQ3yQ3{!#Ub%1WQ36Q37!#sc&!#t$'?Q!#sQ$Q!#sJ0S4a!#X}2!#rX%!s632Q44O4!#Y,b~Q40Q!#pPg!#Ys,W!#YX$!#]['!s}a!#_7$U!#p+&4b!su,!#`984b!sxBUQ40!tl,O7O8S4cO8!#[-H!xG&!zt$!$'L$FQ46!{1&FQ2bf!#4}-f3O2S4dQ2|f3!yi&!#oE@S4e!#JF1<p+02!$fj$!|p%<!|p%!#I'$oO2O2f@fAfEO5!#DP,!#DJ$[!s+$\!s+$]!%;N%H!t+0!{;%!t+-7!}v&!{J%!};$3Q!{g%8p!$$o%!#>Y$cp+01b!{gB!{6E!s+$4!#{=0!s2-!{Hi!#y2'8O1O2S4f!{Xp4f!{X;!ynN!xg4=p+02?!wa-=!wa&ip!#Bw&f8f9f=!xgX!x;%!t+-8!t+&!xJ%!xg%g034!#9'-9!#9'%9!ti$p!#6R&7!#PC'?!#>x$mp!#V'&=p!#HS'!yT'22f~O<g036<S4g!#93/9!tR&!sf%O2O2S4hg01jLS4i!tG+=!u+-!sX'!t1%!sX%j!}A&XQ4jQ!s^-!ud&h!#8#%6VS4kp+02:!uL&:p+02@p!{|'8!uL+@!uL$!ug%>p!#ED'p!#@/%!#by$XfkO;Q!$K`%H!tm&:Q4OO2Q3o!$?7$e7S4l!wM0!tB$!xS%1PQ19O1S4mO2g01\9S4np,1AO1!#;q%!#\W%H!uJ&:!tN$O2Q!sy7!#a-$4mO2!$PV-!te';!#?v$!te$!se3!wi$@!se+Q!tSA!~m$Z!tS5;!uN,!tS%!#?d0<!w9&<p+02Bp!wh':!#?d$4Y!w'$!xI&Qp!$Z9$p+01O!#?X%!uC/=Q4S!uC;!|R$B!uCK!xJ$]!uC5>!sl1O3Q!yO%?!u<&!y/$E!uF+=!yO+!$pM$!uW%Ap!$S?0p!#BV&Qfu!yO5?!us&!sW%!tI$!uW8?!uWP?!tH$!uW5!sl$A!yI@@!t_&Up!$[t'!t_8!|N$C!t_K@!uU&!sl8B!yU<A!w?&Ap+02!tm$!wi$?!#F;-bp!$R#$p!$OO$!s:$V!u8$!s:%T!ya6BQ4H!uO;!x3$E!uOKC!t=$!uO5C!sl1O3p,9SHADOW_okg038;g00MRS4oQ1H!tW9!yp$JO2O2S4p!tZ8!tU$!#6X%f0!t`&Fp!#X;$S4qO!#6<&FQ4OO2S4r!#60+r!sU/YO2S4sO2f0O2!#]P&Q!tiCH!vB<!tf/!sg9Fp+02!$in$4t!sj8S4uQ4q!ta%!uX,sO2Q4u!ts4!tm7I!tm,!t]/4u!sx$!td=I!uM<S4v!v^,v!t[PG!t[;!tQ8J!yN,2Q!tC0!u2$!tB/g039\S4!$D9-E!|C&!tG$Kp!{9'CO4S4x!#4_%!$sI$2Jp+02>O6!~c$!#M>&!$[k&!sK+O2S4y!#G$%yQ3!tL$g03;=S4z!$+4%!sF$4!%IM%!sr7L!sr%KO2S4{!sr&{!sr&Q!sm,{O2Q4tO2!yUB!{;$L!wo>|!sX8K!vv/!t#=J!t#>}!wS,}!sc8I!x&0|O2!$dK$!v/4N!v/%MO2S4~!v/&~!v/4!sU+!$s1$2!#^Z$!tC/I!s=+O2Q!xv0J!xv&!xS$P!to+H!#:T'!$r#$2Np!y4$!xs:!sK'O2S5!}A&50!tv4!sA%!te-J!te-!y&;Q!t%%OO2S5!#Mx%51!t%51!t%2K!s[&!sM%!y>@L!t5%!x=<52!sX8PO!y>CL!tR+!t#:!$+,'Q53!sc8N!t2/5!uC$!y>8!$sr$2QO2S54!vC&4!y>=!$s=$2!$qX$!tC/N!s=+!y>3O!y>&Op+02U!to+M!y>+!$rT$2Rp!yT$!y>:!sK'O2S55!tv&5!x;55!te2O!te-!y>;V!t%%SO2S56!t%&6!t%56!t%2P!s[&O!y>EQ!t5%!x==7!sX8UO!y>C!sM$T!t#>8!y>,8!sc8S!t2/57O!y>;!$th$2UO2S59!vC&9!y>=!$tT$!uj&!tC/S!s=+!y>3T!y>&Tp+02Z!to+R!y>+!$t4$2Vp!yT$!y>:!sK'O2S5:!tv&:!x;5:!te2T!te-!y>;[!t%%WO2S5;!t%&;!t%5;!t%2U!s[&O!y>E!uQ$[!x=><!sX8ZO!y>C!sM$Y!t#>=!y>,=!sc8X!t2/5<O!y>;!$vi$2YO2S5>!vC&>!y>=^!sU%!u8%!tC/X!s=+O2Q11Q!$sF$!s^+`!$oc$O2S5?!s}6aO1!#xp$!sz0[!#y+&S5@g03;]Q4m!s`3b!$p{$S5A!sc2\!#y}$S5Bg03<CQ1QQ5A!$Ee&!sd-!uL%!tI$}!v;3!$vF$2_!sE%!$E|,!sH+d!sH%!&1d%!$De/!$F/-!sV+!$vg$2aO2S5C!$FC2!$]t0!z\%C!s~012M!u93!tP&b!u9:!t?&c!u9=f!sH%d!u9Kg!sV%eO2S5D!u9GD!u95!$J?4!t+'h!t++!uE8!#|T$2f!uE=j!sH%g!uEKk!sV%hO2S5E!uEGE!wXC!tP&i!u9:!t?&j!u9=l!sH%k!u9Km!sV%lO2S5F!u9GF!u94!#f@,g03=fS5G!|\0h!u%+S5H!#4B$!sx%5H!s1+4mO2S5I!s4'!#4C0j!tp&!#4C'!uM0!t<2i!uL%!t<$J!t<0JO2Q!t1;kp+02o!t1+S5K!v[3|!#6i5j!t:+!#6i2S5L!#Qu$!tJ&LO2Q3z!s4&!#7]7l!tP1!#V&3!uk@!u5$!#{u$5M!uk0M!uk>mp+030!vv;!uh8lp+031!uh9N!uh0N!uhDnp+03!#yr$5O!ukV!u5$!#7O%P!uk0P!uk>op+034!s\%Q!un7!}H134O1!$o5$!}E535O1!$X/&!}B636O1!$Xm$!}?F37O1fGO2S5R!}<GRO!}<3!$R[6EQ1Hf!vk$!#ou^Z!t&$QO2S5S!#vW05T!#vWB!#wNE5S!#oh&5TO7!#o`BQ!$:w$1Q!%6\$!#?z'Q!xl%1Q!#>6$!v9-Qf0Q5RfFO2!#oY,!#oS/i2`!$W7$8!s6$`i2a!s6%9!s6$ai2b7!s6$1!$Qn$bi2c!s7&!$:z$ci2d!s7&!t3%di2e!s7&!$<2$ei2f!s7&!$fZ$fi2g!s7&!#qA$gi2h!s7&!$Xv$hi2i!s7&!$Xw$ii2j!s7&!tw%ji2k!s7&!tx%ki2l!s7%2!tx%li2m!s7&!tx%mi2n!s7&!tx%ni2o!s7&!tx%oi2p!s7&!tx%pO3f0O5i2q2Hd!wK$qi2r2He!s2$r!s+$AQ11Q5?Q5@Q4zQ4mQ5B!{Z1!wP$Af0p+02_fpf@O3!sP&!}R/Zp!#Ah&O2g008NS5UQ!$%L%!#t<3\p!#AC$O2S5Vg00dZS5Wf0!#7f%X!|R$12Z!#HU55V!#G@9Y!#332!t2$`!#5E'!#HA:\!u-+!t#:ZO!#HA'Z!sc8^!t2/5YO!#HA%!un7^p!#Br'5XO3f5!s6$fs!vr:_!sU+O2Q!vm>ap!#Aq&S5[Q!v^@!s]4f!uq>\!w8$[!v^@!sk$d!sk>]!v^,]!sc8c!v^0\!v^?cp!#Ci&!v^%:!s6$fv!v^:d!sU+!v^Afp!#C>&S5^!v^M!s]$k!uq>_!sX8jO!zR75^!sk:`!v^,`!sv8h!v^0_!v^?h!u$,!v^$?!s6$fy!v^:i!sU+!v^Akp!#C>+a!v^Mk!#@R0!uq5bQ5K!vB0M!sO:c!vB,c!sO$a!v-+b!v-?mp!#C?'5XO3!#l$&Gp+02n!$0F%bp!#4Z&Q!#pv0!so/o!#AF,dO!#p~&o!si&[p!#S'&S5e!ty,e!si51!sK%f!#q:0fdQ5OffO6!vo,5O!sc0n!#B-'!tK+!u6'!s'$Y!s~%g!tK,g!sf50!xX'!#cX%!v'$5e!um/!s[/30!#A~$2S5hO2S5i!sC54!sx%!#qs/!sK4!u,'5i!uh-!v}6!#D]%j!v#2QQ!w8$5!$+5+5jQ5fO2Q5!#fq%[Q5h!$=X-5i!#C|$5i!#F$%!$>2'31!u+&S5k!$>245kO2S5l!sc&l!sc+!vF%WfD!#:^%m!y?=33!#D^$!u@$nO2S5o!sE56!sE%p!uG,p!sK55!sK%qO2S5r!yC%!|}5f1!ta&s!|B5t!}E234p+038O2O!#;w?!sM%!u8&u!}F:!#tZ+5v!sf8!uY&w!tm&xO2S5yQ5tO2O2i2s3AP!#?]$s!#3O&!w&'?!sX&z!zT05WfE!s?&{!z'$!v['5rQ5{!v:9Q5WfF!s[&|!u>:}Q5sO2Q!uF'5yQ5}!zc%!tj7:!st&~!tj1{Q5Wf@!sB%60O2S61!{w05qO2!tt45}!tq&A!ti&!#6]$62!vC$!sK'tQ5xO2!tc@5!sf%!t`+61Q5Wf;!t]&!#n^+63!vW%!tV/6!#6z-Wf<!s[&4!vL965!ss,5!vW&!tg5!$]|$!y#/2!yg,66!sC$FQ5o!$[8%012Zp+01AQ5mfC!$_i'5m!si5!yj%67O!%Eb&!t8$5n!sy&2XQ5|!%J0'!#3m'60f?!s}%61!s^0u!s^+!}y25!t~-8!su0p+01BQ64f;!tw+64Q5w!t`168!t`-Wf>!vt&9!tj55Wf8!sD&:f7!us,Wf=!s=&;Q6:!t+1!tx/6p+03!$:e$1H!#4|'!t6%|f0!#TV'012ZS6<f5Q5Wf!#[,$S6=fG!#l'$!s[$Q6=!#5N$6=!#5N&!t>57!t>,6<fq!wy'!#6w+m!sj%5m!sj=8!sj06!wf'!tV,!u4%Q60!sj=9!sj0r!wX'!sj,4!sj&4!#7j/fL!}o1Wf!#?V$S6>!uu%5WfC!s8&?!{R,?Q69O2Q6>!y%%@!#3q1f1!|85A!|`&I!~;/!|z-m!|p:B!tD,B!sO$z!t]&CO2S6DQ6AO!~g8fG!z7$!ti4N!#[K-6E!t4&Ff1O2Q!t;'6DQ6F!s}:B!s}36FfIO2S6G!tY$!s;'AQ6CO2!sm==!sm06G!tl&D!uw5H!s{,!#Xl$!sz7!x/-L!v>&IQ5WfG!s3&J!x9%B!s5&K!sz,KQ6;O2Q6I!y',Q2XfM!vE0!y<0f0fIO2Q!tg1?!$5Y72XfC!so0M!z,06EfI!#Aa0f?O2Q6E!so-!$V<A!s%+!$VE1?g00kJS6N!%E0$l3!tG$!us$OQ3AO3S6P!$VZ'!sb3Q!s]$Q6OQ3@!$W%5O3!$Np2!s+%F!%Jw8EQ1Hf5O2f3!$NrMg03>WS6Q!$N2Yg00nJS6R!s7$U!#^S%!uu%SO3S6TQ!sB&!$O]'!%K;$6UQ6S!%1w&!sI08O2S6V!sD$S6W!%6{HX!vd$W!so16O2S6X!t5/T!%71+!#`-&!uo\Q3]Q6U!%4/-6V!%I{$6Y!u'OYQ6X!sl&]!$XU,!$Q^F!s+$S!s+$Ti2t4__x5!s4$tQ!zs2!}m,!}p$!#R0+Wf3!wt&!#Z%+6ZQ5Wf4!sJ+!#{=%!si'46!%\d$Xf4f2O2S6[!s`,[f5O2Q46O!#bI1!s+$!%If/!s+$tf0fCfH!~b-fRf5O!#`v$!#bo5!s+$`Q3oQ6MQ3wO2Q3t!s1%!#hl2!&B6$3=O2S6\O2S6]!#hu5B!sK%>O2S6^O!#h{9!&>k$3?O2S6_O2S6`O!#`P/S6a!#i/8D!s_%@O2S6b!%AR36c!#i556b!vW2MS6d!uQ3!t_&AO2S6eO2S6f!uQ6!tK&BO2S6g!uQ;!$M%$3CO2S6hO2S6i!uQ3j!uQ9!&<Q$3DO2S6k!uQ5l!uQ7k!uQ5m!#zS=3G!t2-nO2S6o!u]6!&:T$3EO2S6p!u];I!sK%FO2S6qO2S6r!u]3s!u]9!&9F$3GO2S6t!u]5u!u]7t!u]5v!uQ3!t_&HO2S6wO2S6x!uQ6!tK&IO2S6y!uQ;!$D,$3JO2S6zO2S6{!uQ3|!uQ9!$Cr$3KO2S6}!uQ5~!uQ7}!uQ470!#;p/!#t603G!u6&O2S7!#S2%7!#30$bQ71O!#t9;3I!ti&O!#v~6S73!t73H!uH%!t7$!#4e$S75!t7'4!t7>Jp+03N!t7<6!#x:7!tm%!t=&7!#D{2S78!#B,$79!tP'8O!#x@A3K!tV1S7:!#B|2!ti3;!uz3!uA$M!tc%!#PZ%7=!tP'<!uz>Lp+03O!uz<>!uz9!u$$P!t=%?!uz5@!uz&A!tP'@!uzDMp+03R!uz-B!uzCC!uz3!uA$!&6L$7!#[v%7E!tP'D!uz>Np+03S!s_%!#W]%7G!t=3Hp-0!#<F2!s%9!#Cl1!%hT'!s%>=O1O1S7IO1S7JO1S7K!s7%LO1S7MO1S7NO1S7O!v}%P!t%&!#Dl+!t2$7OO2O3S7QQ!%jj&ib!s-%jK!s-&l!#B^%!sX'M!sX%R!tz07KO2Q6P!%@a$!#Ek%S7S!uO3!tL3NO2O3!so1LO2!s71I!t$-!s~&T!s~&!s/,S!#G$-!#G+<!%jl2!s609!#G5%<O2S7UO4!$o0$!s9$6O2!#G\-!#Gb,7O2f5!s2&:!sL$3!sF08O2S7Vf<!s5&;O2S7WO!$xJH!$vn\!#G`&3V!xl%X!$wrl6!$#J&S7Y!%ifI!tb/4Q14!te$S7ZO1O2!#F>&8O8!tk`7Xg00mcS7[!#I&+!swD!$&G[3Q!#H~HQ!%[U/O7S7\!u\bQ7[!vi0!%ou+7]!xZ%^!ut~!ut%!#MI$4f!#N/$7_!t?&g0107!sc7f>O6S7`!z=e!$xZ-!ue%!zJ+a!{Af!vYM!tvK2[!tq-b!$zMe6TQ7_!#Ob%\!t|g!$3N%!t|$7]!t|+!szf6X!srnV!srnU!sr4!~f]]!~fI]!%-23!s$%S7c!s1'!s$,!#TvR!#Tn$i2u4__x6!s4$ui2v4__x7!s4$vi2w4__x8!s4$wi2x4__x9!s4$xi2y5__x1!#I?$yi2z!s5$!%xC$zi2{!s5$!#^0${i2|4__p!sC%|!#@lJ2FQ2bf:!#B+,f=!#Aa2d!#~M$f;Q5W!#u}%O3S7eQ1`Q4dQ2Ff3!%Nt$2S7f!sR&=f;O3!#iE,~O2f@O2S7g!%1W%>O2S7h!tA&!s3$iQ!s6&XQ6:!#gO$2!%y|%1Q!sI%jQ!s%+!#yg+Xf=!sD%k!#Mn$7k!#E65!s+5S7l!sGA!s+8!#XL=!s+$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|f0Q2|Q5Wf!$B>$!#XP$!#FI6!#G&%!#i`%7m!sH5!#I1%n!$$^$3N!$$^$3:p+039O2O2!sY5R!sY%of!$VA+3!$cQ$3PO2S7p!s=4QO2S7q!s=4RO2S7r!s=4SO2S7!#|:+fVf3fUfyp+01FfDp!%H%&Op+01SfHp!%@#&ap!%4o&eOJ!#\$,a!s+$b!s+$c!s+$d!s+$e!s+$!&%m$g!s+$!%~t$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$pi2}!$=a%!$?J$}i2~!s7&!#]R$~O3O6Q3oQ6L!#]>+LQ3wQ6]Q6aQ6cQ6dQ6fQ6jQ6lQ!#XX16oQ6sQ6uQ6vQ6xQ6|Q6~Q!#Sr172Q73Q75Q76Q79Q7;Q7=Q7>Q7AQ7CQ7EQ!#Kv[!#J|'!#Jf&Q!#J=2J!#J=6t!#I=3!s/+t!#IFHFf2!s1&7Vf6Q!#H$$!#Hv2!#IU%5!s62:Q!#I[%!#I#09O2f7!#j'-O!#Hw~!#<f$ZO2S7u!#;%I!#HEW3Q!#H=quQ!#H8N!#Fubu!#Fu06!#Fh$v!#Fh~!#Fh,3W!#Fh%w!t?'!#FKF!#EiD!#D@b!#F3$v!#F3g!#E4'w!#E4:!#@9l!#@1$!#@%$!#?y$!#?q$!#?h$!#?_$!#?V$!#?NP7dQ7eQ!#>],:O3Q7gQ7h!s%$iQ!#<|~!#<|O[!#<|,7GQ7FQ7nQ7o!#<I1Bp!#k{$O2f[Q7pQ7qQ7rQ!#;7-`f1f_!#;7$GfF!#;7'Sp+01XfJ!#;7~!#;7B!s+$}!s+$~O3O!#En$sQ4lQ6!$4\$g03?;S7xf=Q4m!#if2!%BR$3!%r0%!#i`&6\!#iL16^!#Bb2!#i2/6_!$Z_?!#qN/!$g$4!#rK&@!tS2e!tS3g!tSAh!tSAi!tS3!#oG<F!#q4'!t_0n!t_3p!t_Aq!t_Ar!v4AH!#oI'!tS0w!tS3y!tSAz!tSA{!tS2!#mK=F!td%2O2S7y!|g%!#f?%y!#f?=Hp!#ol$!#i;7!#nV7!%:7$7z!t10z!#nSBM!t1;!#jC7Hp!#o-/!#j@/{!#36$!tG&{!#j=7!#l7%!#i~@Q5GQ!#nE&!st&7!u=/7:!tyGJp!#lt/!ty0|!ty0|!ty9D!tyK?!ty0?!ty0!$]s1!&=<El\!#;eT6SQ7[Q3~!#Au&6!&<F<!%D4$mQ2bO3g010[S7}!tj%!&<O/!#6x~!#6x,S7!#Jv$4lQ6K!#OB%xfBQ4mQ!s@-J!s@+G!s@2I!s@+L!s@,i303Rn2pB2130i313Rb!s3%1i323Rn1!s3$2i333Rb!s3%3i342Y!sL%4!s+%i352Y!sD%5!s+%!yu02p!$Q#&f4O6!sA55!sA$9O6Q67f>O6Q66fCf2O7!tX%!tD%!u{$s!s+%i362Q4pB0136i372q!s2%7!&oh$!&x0'1!+4$$4!yi$212=i382Q3!sR$8i392q!s2%9!s^E:2Q2!sR$:i3;2q!s2%;!s^E<2Q1!sR$<i3=2q!s2%=!s^E>2P8!un$>i3?2D!uV%?i3@2_H!s2$@!sj70!s#$!sj$Di3A2D!uV%A!sXKB2D!uP%B!sXKC2D!uJ%C!sXI!%KZ%Ep!%rl$f1O6!s9/dO2f6O6!$Xv%EQ4NO2f2!s7-!%Od$!&#=$O2S80O2!$HM$!%Pc-EQ4xQ1YQ80!sz$Q4N!t=%4O4ei3D2S!~@$3Di3E2L!ug%Ei3F2V!s2%!'#K%n21!&~g+!um2G2L!um%Gi3H2V!s2%H!s^C!z{'I2U!|M%Ii3J2U!{G%J!s+$!sP$32i3K2C!x'%Ki3L2C!th%L!v}2!t000!yO$M2C!t\%M!sR+1!t\8=i3N2A!t2%Ni3O2A!t2%O!t2EP2A!t2%P!t2Cp!#3'+5i3Q3EN!u{$3Qp+01YO6O8Q2ReQ1JQ1H!&~a,2O4i3R3L!#4G%R!u#'S3L!#4M%S!s9'T3L!#4S%T!s9'U3L!#4Y%U!tT'0!sE$013U!uT?212!{,%!#LQ$C!sRHR!sRIi3V2F!vT%V!sXKW2F!wZ%W!sX11!sX<X3Fs!t3%X!sYKY3Fs!t4%Y!sYKZ4Hhi!t5%Z!sZK[4Hhi!t6%[!sZK\3Hap!sY$\!sYIfff0!#Ke%=!&59'!v$%!&_~$CQ1!&rH$o!&_x+!+05&!+5f$Q1qO!++t$!s>3!+0]-p-0f0Q7}Q31!+-3/!tZ&012Ag00gG!+-5&7}g01`FQ1nf0O2!te5!&NW;C!s+$Y!sR-B!s+$!$C0$!$l;$2!y`-1!v:$12112A12!wd%1!sF9!$y1$!t8+B!s+$1!t8-@!s+$!#n$$!#n<$6!t8h@!t84?!s+$:!s+$9!t2=!sj-?!sj4>!s+$<!s+$;!sj@3!sj&>!sj%i3]2HKpB213!$DQ$!sv%=i3^2H!~B%^i3_5model!s5$_i3`4FULL!s4$`i3a1!~d$3ai3b1E!s1$!&cS$Ei3c2n!{]%ci3d2b!s2%di3e2n!|Q%ei3f2b!s2%fi3g2cs!s2$go").
Qed.

Lemma expr_vars_lt_mono : forall b b' e, AP.expr_vars_lt b e = true -> (b <= b')%nat -> AP.expr_vars_lt b' e = true.
Proof using .
  intros b b' e H Hle. induction e; cbn [AP.expr_vars_lt] in *; try reflexivity;
    try (apply andb_prop in H as [H1 H2]; rewrite (IHe1 H1), (IHe2 H2); reflexivity); try (apply IHe; exact H).
  apply Nat.ltb_lt in H. apply Nat.ltb_lt. lia.
Qed.
Lemma sr_vars_lt_mono : forall b b' sr, AP.sr_vars_lt b sr = true -> (b <= b')%nat -> AP.sr_vars_lt b' sr = true.
Proof using .
  intros b b' sr H Hle. induction sr; cbn [AP.sr_vars_lt] in *; [reflexivity|].
  apply andb_prop in H as [H1 H2]. rewrite (expr_vars_lt_mono _ _ _ H1 Hle), (IHsr H2). reflexivity.
Qed.
Lemma sr_vars_lt_upd : forall b sr n e, AP.sr_vars_lt b sr = true -> AP.expr_vars_lt b e = true -> AP.sr_vars_lt b (sr_upd sr n e) = true.
Proof using .
  intros b sr n e. revert sr. induction n as [|n IH]; intros sr Hsr He.
  - destruct sr; cbn [sr_upd AP.sr_vars_lt]; cbn [AP.sr_vars_lt] in Hsr; rewrite He; [reflexivity|].
    apply andb_prop in Hsr as [_ H2]. rewrite H2. reflexivity.
  - destruct sr; cbn [sr_upd AP.sr_vars_lt]; cbn [AP.sr_vars_lt] in Hsr.
    + rewrite IH by (reflexivity || exact He). reflexivity.
    + apply andb_prop in Hsr as [H1 H2]. rewrite H1, (IH _ H2 He). reflexivity.
Qed.

Fixpoint ext_list (E : env) (nx : nat) (vals : list word) : env :=
  match vals with
  | [] => E
  | v :: rest => ext_list (ext1 E nx v) (Datatypes.S nx) rest
  end.

Lemma ext_list_agree : forall E nx vals, env_agree nx E (ext_list E nx vals).
Proof using .
  intros E nx vals. revert E nx. induction vals as [|v rest IH]; intros E nx; cbn [ext_list].
  - apply env_agree_refl.
  - eapply env_agree_trans; [apply ext1_agree|]. eapply env_agree_le; [apply IH | lia].
Qed.

Lemma ext_list_at : forall E nx vals i, (i < length vals)%nat -> ev (ext_list E nx vals) (nx + i) = nth i vals (Z_to_bv 64 0).
Proof using .
  intros E nx vals. revert E nx. induction vals as [|v rest IH]; intros E nx i Hi; cbn [length] in Hi; [lia|].
  cbn [ext_list]. destruct i as [|i].
  - rewrite Nat.add_0_r. pose proof (ext_list_agree (ext1 E nx v) (Datatypes.S nx) rest) as [Hag _].
    rewrite <- Hag by lia. cbn [nth]. apply ext1_at.
  - replace (nx + Datatypes.S i)%nat with (Datatypes.S nx + i)%nat by lia. cbn [nth]. apply IH. lia.
Qed.

Lemma regs_ok_sr_fresh : forall E sr R rs nx,
  regs_ok E sr R -> AP.sr_vars_lt nx sr = true -> Forall (fun r => 0 < r < 32)%nat rs ->
  regs_ok (ext_list E nx (map (fun r => getr R (Z_to_bv 5 (Z.of_nat r))) rs)) (sr_fresh sr rs nx) R.
Proof using .
  intros E sr R rs. revert E sr. induction rs as [|r rest IH]; intros E sr nx HR Hsr Hrs; cbn [sr_fresh map ext_list].
  - exact HR.
  - apply Forall_cons_iff in Hrs as [Hr Hrest].
    apply IH.
    + apply regs_ok_respell.
      * eapply regs_ok_agree'; [apply ext1_agree | exact Hsr | exact HR].
      * exact Hr.
      * cbn [edenot]. rewrite ext1_at.
        pose proof (regs_ok_agree' nx E (ext1 E nx (getr R (Z_to_bv 5 (Z.of_nat r)))) sr R (ext1_agree _ _ _) Hsr HR) as HR'.
        etransitivity; [exact (HR' (Z_to_bv 5 (Z.of_nat r)))|]. unfold sr_get.
        assert (Hnz : bv_eqb (Z_to_bv 5 (Z.of_nat r)) 0%bv = false).
        { unfold bv_eqb. apply Z.eqb_neq. rewrite Z_to_bv_unsigned. unfold bv_wrap.
          change (bv_modulus 5) with 32%Z. rewrite Z.mod_small by lia.
          replace (bv_unsigned (0%bv : bv 5)) with 0%Z by reflexivity. lia. }
        rewrite Hnz, ridx_lit by lia. reflexivity.
    + apply sr_vars_lt_upd; [eapply sr_vars_lt_mono; [exact Hsr | lia] |]. cbn [AP.expr_vars_lt]. apply Nat.ltb_lt. lia.
    + exact Hrest.
Qed.

Lemma havoc_sound : forall E cs R FULL model rs cs',
  cs_ok E cs R FULL model -> node_havoc nx0 cs rs = Some cs' ->
  exists E', (env_agree nx0 E E' /\ env_agree (nxt cs) E E') /\ cs_ok E' cs' R FULL model /\ pc cs' = pc cs.
Proof using SINV_agree argH_agree.
  intros E cs R FULL model rs cs' HC H. unfold node_havoc in H.
  destruct (fresh_ok nx0 cs && forallb (fun r => Nat.ltb 0 r && Nat.ltb r 32) rs)%bool eqn:Hc; [|discriminate].
  injection H as <-. apply andb_prop in Hc as [Hf Hrs].
  destruct (fresh_ok_parts cs Hf) as (Fsr & Fkn & Fmaps & Fallow & Fbrk & Ffd & Fle).
  set (E' := ext_list E (nxt cs) (map (fun r => getr R (Z_to_bv 5 (Z.of_nat r))) rs)).
  assert (Hag : env_agree (nxt cs) E E') by apply ext_list_agree.
  exists E'. split; [split; [eapply env_agree_le; [exact Hag | exact Fle] | exact Hag]|]. split; [|reflexivity].
  pose proof (cs_ok_agree E E' cs R FULL model Hag Hf HC) as HC'.
  destruct HC'; constructor; cbn [with_ss a_ss mk_ss s_regs s_log s_know kn a_maps a_totsz a_ylo a_eager a_vis a_abytes a_brk a_fd a_tidset]; try assumption; [|reflexivity].
  apply regs_ok_sr_fresh; [exact (co_regs _ _ _ _ _ HC) | exact Fsr |].
  apply Forall_forall. intros r Hr. pose proof (proj1 (forallb_forall _ _) Hrs r Hr) as Hb.
  apply andb_prop in Hb as [H1 H2]. apply Nat.ltb_lt in H1. apply Nat.ltb_lt in H2. lia.
Qed.

Fixpoint kn_bigexprs (K : nat) (k : list kentry) : list expr :=
  match k with
  | [] => []
  | KWord a w v :: r => if bigb K v then v :: kn_bigexprs K r else kn_bigexprs K r
  | _ :: r => kn_bigexprs K r
  end.

Lemma kentry_vars_lt_mono : forall b b' K, AP.kentry_vars_lt b K = true -> (b <= b')%nat -> AP.kentry_vars_lt b' K = true.
Proof using .
  intros b b' K H Hle.
  assert (E1 : forall e, AP.expr_vars_lt b e = true -> AP.expr_vars_lt b' e = true) by (intros; eapply expr_vars_lt_mono; eassumption).
  assert (A1 : forall a, AP.saddr_vars_lt b a = true -> AP.saddr_vars_lt b' a = true) by (intros [? ?]; unfold AP.saddr_vars_lt; apply E1).
  destruct K; cbn [AP.kentry_vars_lt] in *;
    repeat match type of H with (_ && _)%bool = true => apply andb_prop in H as [H ?X] end;
    repeat match goal with
    | Y : AP.expr_vars_lt b ?e = true |- _ => rewrite (E1 e Y); clear Y
    | Y : AP.saddr_vars_lt b ?a = true |- _ => rewrite (A1 a Y); clear Y
    end; reflexivity.
Qed.
Lemma kn_vars_lt_mono' : forall b b' k, AP.kn_vars_lt b k = true -> (b <= b')%nat -> AP.kn_vars_lt b' k = true.
Proof.
  intros b b' k H Hle. induction k as [|K k IH]; [reflexivity|]. cbn [AP.kn_vars_lt] in *. apply andb_prop in H as [H1 H2].
  rewrite (kentry_vars_lt_mono b b' K H1 Hle), (IH H2). reflexivity.
Qed.

Lemma kn_bigsubst_sound : forall K k nx E2 M,
  know_ok SEGS E2 M k -> AP.kn_vars_lt nx k = true ->
  (forall i, (i < length (kn_bigexprs K k))%nat -> ev E2 (nx + i) = edenot E2 (nth i (kn_bigexprs K k) (ELit 0))) ->
  know_ok SEGS E2 M (fst (kn_bigsubst K k nx)).
Proof using .
  intros K k. induction k as [|x r IH]; intros nx E2 M HK Hv Hvals; [constructor|].
  inversion HK as [|x' r' Hx Hr]; subst. cbn [AP.kn_vars_lt] in Hv. apply andb_prop in Hv as [Hvx Hvr].
  cbn [kn_bigsubst]. cbn [kn_bigexprs] in Hvals.
  assert (DFLT : (forall i, (i < length (kn_bigexprs K r))%nat -> ev E2 (nx + i) = edenot E2 (nth i (kn_bigexprs K r) (ELit 0))) ->
                 know_ok SEGS E2 M (fst (let '(r', c) := kn_bigsubst K r nx in (x :: r', c)))).
  { intros Hvals'. pose proof (IH nx E2 M Hr Hvr Hvals') as IH'. destruct (kn_bigsubst K r nx) as [r' c]. cbn [fst] in *. constructor; [exact Hx | apply IH']. }
  destruct x as [a w v| | | | | | | | |]; try (apply DFLT; exact Hvals).
  destruct (bigb K v) eqn:Hb; [|apply DFLT; exact Hvals]. clear DFLT.
  pose proof (IH (Datatypes.S nx) E2 M Hr ltac:(eapply kn_vars_lt_mono'; [exact Hvr | lia])) as IH'.
  destruct (kn_bigsubst K r (Datatypes.S nx)) as [r' c] eqn:Hs. cbn [fst]. constructor.
  - cbn [kentry_ok] in Hx |- *. destruct Hx as (H1 & H2 & H3). split; [exact H1|]. split; [exact H2|].
    rewrite H3. f_equal. f_equal. cbn [edenot]. symmetry. replace nx with (nx + 0)%nat by lia. rewrite (Hvals 0%nat ltac:(cbn; lia)). reflexivity.
  - apply IH'. intros i Hi. replace (Datatypes.S nx + i)%nat with (nx + Datatypes.S i)%nat by lia. rewrite (Hvals (Datatypes.S i) ltac:(cbn; lia)). reflexivity.
Qed.

Lemma node_havoc_nxt : forall cs rs cs1, node_havoc nx0 cs rs = Some cs1 -> nxt cs1 = (nxt cs + length rs)%nat /\ pc cs1 = pc cs.
Proof using .
  intros cs rs cs1 H. unfold node_havoc in H.
  destruct (fresh_ok nx0 cs && forallb (fun r : nat => Nat.ltb 0 r && Nat.ltb r 32) rs)%bool; [|discriminate].
  injection H as <-. split; reflexivity.
Qed.

Lemma havocbig_sound : forall E cs R FULL model K cs',
  cs_ok E cs R FULL model -> node_havocbig nx0 cs K = Some cs' ->
  exists E', (env_agree nx0 E E' /\ env_agree (nxt cs) E E') /\ cs_ok E' cs' R FULL model /\ pc cs' = pc cs.
Proof using SINV_agree argH_agree.
  intros E cs R FULL model K cs' HC H. unfold node_havocbig in H.
  destruct (node_havoc nx0 cs _) as [cs1|] eqn:Hh; [|discriminate].
  destruct (fresh_ok nx0 cs1) eqn:Hf1; [|discriminate].
  destruct (kn_bigsubst K (kn cs1) (nxt cs1)) as [k' c] eqn:Hs. injection H as <-.
  destruct (havoc_sound E cs R FULL model _ cs1 HC Hh) as (E1 & [Hag0 Hag1] & HC1 & Hpc1).
  destruct (fresh_ok_parts cs1 Hf1) as (Fsr & Fkn & Fmaps & Fallow & Fbrk & Ffd & Fle).
  set (vals := map (edenot E1) (kn_bigexprs K (kn cs1))).
  set (E2 := ext_list E1 (nxt cs1) vals).
  assert (Hag2 : env_agree (nxt cs1) E1 E2) by apply ext_list_agree.
  assert (Hnx : (nxt cs <= nxt cs1)%nat).
  { destruct (node_havoc_nxt cs _ cs1 Hh) as [-> _]. lia. }
  exists E2. split; [|split; [|rewrite <- Hpc1; reflexivity]].
  { split; (eapply env_agree_trans; [|eapply env_agree_le; [exact Hag2 | lia]]); assumption. }
  pose proof (cs_ok_agree E1 E2 cs1 R FULL model Hag2 Hf1 HC1) as HC2.
  replace (with_ss cs1 (mk_ss (pc cs1) (s_regs (a_ss cs1)) k' (nxt cs1 + c))) with (set_kn (bump cs1 c) k') by reflexivity.
  apply cs_ok_set_kn.
  - destruct HC2; constructor; cbn [bump with_ss a_ss mk_ss s_regs s_log s_know kn a_maps a_totsz a_ylo a_eager a_vis a_abytes a_brk a_fd a_tidset];
      try assumption; reflexivity.
  - replace k' with (fst (kn_bigsubst K (kn cs1) (nxt cs1))) by (rewrite Hs; reflexivity).
    unfold Mr. change (hid E2 (bump cs1 c) model) with (hid E2 cs1 model).
    apply kn_bigsubst_sound; [exact (co_know _ _ _ _ _ HC2) | rewrite kn_vars_lt_eq; rewrite <- kn_vars_lt_eq; exact Fkn |].
    intros i Hi. unfold E2. rewrite ext_list_at by (unfold vals; rewrite length_map; exact Hi).
    unfold vals. change (Z_to_bv 64 0) with (edenot E1 (ELit 0)). rewrite map_nth.
    eapply (edenot_agree' (nxt cs1)); [apply ext_list_agree|].

    clear - Fkn Hi. revert i Hi. generalize (kn cs1) Fkn. intros k Hk.
    induction k as [|x r IH]; intros i Hi; [cbn in Hi; lia|].
    cbn [AP.kn_vars_lt] in Hk. apply andb_prop in Hk as [Hx Hr]. cbn [kn_bigexprs] in Hi |- *.
    destruct x as [a w v| | | | | | | | |]; try (apply IH; assumption).
    destruct (bigb K v); [|apply IH; assumption].
    destruct i as [|i]; cbn [nth]; [cbn [AP.kentry_vars_lt] in Hx; apply andb_prop in Hx as [_ Hx]; exact Hx | apply IH; [exact Hr | cbn [length] in Hi; lia]].
Qed.

Definition upd (E : env) (J : nat) (w : word) : env := Env (fun n => if Nat.eqb n J then w else ev E n) (eb E).

Lemma esubst_denot : forall E J e x, edenot E (esubst J e x) = edenot (upd E J (edenot E e)) x.
Proof using .
  intros E J e x. induction x as [z|n|op a IHa b IHb|op a IHa b IHb|op a IHa b IHb|op a IHa b IHb|sx lo n a IHa|sx k i n];
    cbn [esubst edenot]; try reflexivity.
  - cbn [upd ev]. destruct (Nat.eqb n J); reflexivity.
  - rewrite mkAlu_denot, IHa, IHb. reflexivity.
  - rewrite mkAluw_denot, IHa, IHb. reflexivity.
  - rewrite mkMd_denot, IHa, IHb. reflexivity.
  - rewrite mkMdw_denot, IHa, IHb. reflexivity.
  - rewrite IHa. reflexivity.
Qed.

Lemma upd_agree : forall E J w, env_agree J E (upd E J w).
Proof using . intros E J w. split; [|reflexivity]. intros n Hn. cbn [upd ev]. destruct (Nat.eqb_spec n J); [lia|reflexivity]. Qed.
Lemma upd_at : forall E J w, ev (upd E J w) J = w.
Proof using . intros. cbn [upd ev]. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma upd_upd : forall E J w w', upd (upd E J w) J w' = upd E J w'.
Proof using . intros [f g] J w w'. unfold upd. cbn [ev eb]. f_equal. apply functional_extensionality. intros n. destruct (Nat.eqb n J); reflexivity. Qed.

Lemma estart_asubst : forall E J e a, estart E (asubst J e a) = estart (upd E J (edenot E e)) a.
Proof using . intros E J e [b o]. unfold asubst, estart. cbn [a_base a_off]. rewrite esubst_denot. reflexivity. Qed.
Lemma adenot_asubst : forall E J e a, adenot E (asubst J e a) = adenot (upd E J (edenot E e)) a.
Proof using . intros E J e [b o]. unfold asubst, adenot. cbn [a_base a_off]. rewrite esubst_denot. reflexivity. Qed.

Lemma kentry_ok_ksubst : forall E J e M K,
  kentry_ok SEGS E M (ksubst J e K) <-> kentry_ok SEGS (upd E J (edenot E e)) M K.
Proof using .
  ltac2:(KReplay.run1z (kr_t_AsanPlanSound ()) [] "#%8up%1p%2p%3p%4p%5p%6p'2g0000S10g00PFS11g001DS12g01[VS13g009RS14g00:0S15Q!s%1g00:US16O1O1O1S17!s/'8O1S19O1S1:g01bJS1;Q13Q14Q17O1S1<O1S1=O1S1>pB1000g01blS1?g03?\S1@f4f3g00;:S1Af4f2O2O3Q10Q!sH$A7S1Bg022GS1Cp,4SEGSf6f3g03APS1Df5f4f0O3O4Q!sF,1f3f0O4O2f1g03BbS1EQ11Q12g00MRS1Fg0040S1Gg01g[S1HQ1@f;f:Q1Af;f9O2O3S1If2O2S1JQ1GQ1Bg0079S1Kg03D8S1Lf2g00^FS1MQ!s%7g00^e!v@%!s$,S1NO2S1OQ1KQ1Kg007TS1Pg0080S1Qf0O2S1R!s@%ZLS1Sf0g00=Lg00=iS1T!wN$!wF$Q1TQ18O1O2S1UO2S1V!sy$PQ1Qg03DRS1Wf2!sE%XQ!t0$TgS1Yf0Q!s?'Q1UO2!s$%g004NS1ZQ1;g00B<Q!ws%[O1S1\g03E2S1]!vx'9g03F>S1^f<g03GSS1_f;f:f3O3O2f2O4g01g9S1`Q1[g03HeS1af2Q1A!sV$ImS1b!sV$1O3!tL%S1c!s1%!u8$!v9&!uA%Q1Hf7f3O2S1dO2S1e!s@$SQ1d!u4$S1f!s7$X!sT$Y!s=$!uT5Q1ZQ1\Q!u8-Q1^!s}%f2O4Q!tx$Q!ts'7f1!s_&!tE$gO2S1hO2i201zpB0120Q1FQ1:Q1^Q!y7'i!s6$B!u68Q1@f<f;!uv$f:!yn%j!uI%kO2S1l!uI'k!uI&m!uI1k!uI7S1n!uL5f0!uE%!vl+!u,$11b!u,$1!u,'AQ1I!z#%o!u,4n!vJ8Q!u#%!vK2f0!vD'!t:&!t5%g00@US1p!sv$Lf1Q!{X%q!xE36!vY%rO2S1s!uz'r!uz&t!sQ-Wf1!{-%u!v1'r!s;+!xT?8Q1^!t4%f1!u//1Q1Af6!u4&!wU$v!vq%wQ1h!#4M$S1xQ1xQ1wg03K?S1y!v>$gQ1h!z^68f4O2S1z!z~&SQ1z!te$!u903!t|%!u6%z!s8-!u6=:Q1^!t'%f3!u6/3Q1Af8!v\%{!wI'Q1y!tc09f5O2S1|O2S1}!tf'|!v|&~!ti04!ti/|!s8-!z+,20!tl4;Q1^!t4%f4!tl/4Q1Af9!{F$2!|W%3S2!v&%Lf4!x{$Q1KQ20Q2!um%!t&6<Q1^f:f6O2f5!t&/5Q1Af:!w5$2!#3B$3!un$!uk';f7O2S2!sF$5!uk&24!uk%26!uk06!uk-24!s8-!uk&S27!u&&6!u&+1KQ25Q27!wr6=Q1^!tM%f6!u$/6!#9E$5!z&'!uh%!tj'1Hf<f8O2S28!yH57!tp/8!s8-!tp&!up$!sj$=f9O2S29!u_&:!sm08!sm/9!s8-!sm$S2;!u]&8!u]/!sd%2!s}$<!un$:Q2;!zd8?Q1^!tP%f8!up/8Q1Af=f7!up1!tj19!z8/Hf>f:O2S2=!sA-U!u`+!sZ':!~j$2>!s],?f;O2S2?!sD+!u~&@!uP&:!uP6?O2S2A!y9'?!sX&B!ua$>Q2@O!}I9AQ1^!t>%f:!uc/:Q1Af?f9!uc1!tr-@f<O2S2CQ1Wf;!tr+Q1pQ1Lf<!to51HfAf=O2S2DO2S2E!tx'D!tx&F!vf0<!v2%G!xU'D!s;+!sU&HO2S2IO2S2JO2S2K!uO4CQ1^!t@%f<!uO/<Q1AfAf;!uO'S2LO2f9Q1pQ2KQ2L!s/$EQ2Jf5!s1$FQ2If3!s1$GQ2Hf1f0O4O4O4f6O4O4i222H5pB0122i232H3!s2$3f0O5i242H4!s6$4i251H!s1$5f0O!sW%3i262H1!s2$6f1O5i272H!#9k$7!sR26i282H0!s2$8!s<+5S2MQ2MO4!#;:&!#:21!v:$N!w1&1J!vZ&!#8>$!#9r'JQ!#9rIi!#9l3o!y3-1wO2e!~{$Q1bf:f9f0O3O2S2Pg03K\S2Qf;!s=&4O6Q1^f;Q1_!s8$!wM$RO2S2Sg03M@!sO&2!sO%Hf;Q!sD%Tg03NeS2U!sG,S2VO6!ut/g03PJS2W!s[$!uP'3!uE62S!uE32P!uE/!vl'2Wf6f2!sp-v!v@%e!tD$!#Hl';f8Q1Df:f9g03Qcf2!y@$3S2X!#I=16f8Q2XO4O2ei291v!x7$9i2:1w!s1$:i2;1a!s1$;!sl'Q1EQ12Q1FQ1G!#B_%9!#4>$9f7!{+%Yf!|@$Z!#IO$!xu'R!s+$!#Go-08hS2[Q19Q1Af:Q1bf9f8f1O3S2\O2O2S2]!#4p&f0Q!s3%!#;},^!t-$!t$%Sf0Q!sq+!xd+!#E<$2_O2S2`!s[%a!wE$>f9g01=YS2b!sZ$Yf2!#Eo$S2cO1S2d!wR$=Q2bQ1<Q1QO2S2eO2S2fO3!#@S$i2<1ipB112<!#3d45f!sq$g!s@&SQ2g!#9y1!tz+5!tF'h!ua'Q2gQ!s4%!ub-i!ub;6f!sH&j!s,%k!uV'Q!uQ'!#I\$4O2S2l!#HL%1S2mQ!uB,!u=%S2nO2S2o!#EA%!#HW'AQ2Yf0O2S2p!#FP,!ud,Q1@f:f!x2%f8!xp%q!uw%r!uw,r!uw7!s}%sO2S2t!us'rQ2s!us2u!us7!#Jg&S2v!ui7Q1jf4O2!ug,w!ug4O2Q!ud+1Q!#Gz%!x4-4!{,%x!u;,x!x4;4!#Fo$S2y!x4,xQ!s4%!u?-z!u?3h!s>%{!u8&8!w{06f3!u7/|!u7$S2}!u:1S2~Q2o!#H$%30Q30Q2~Q1yQ2iQ2nQ2oQ!yS=7f3!tO$3!zB%3!#6i$>f:!tV08f5O2S33!tY+34!vj4!#?++2lO2S3!#DO'l!vQ23!#Ag,l!s4&!#DD&3!#Dt$KQ35Q36O2S37!u0;8f4!sY%8!s,%9!u0&;!u009f!sl$:!u0,;!xt7!t|+33!t|38!t|+33!s4&!t|+!uk%SQ3:!#:k$3=!y069!#Eu$S3>!sp,:Q!s4%!#DS$3?!z703:!tO%3=Q3?!sG%@!u|;:f6!sH%A!s,%B!u|&=!u|0;f8O2S3C!u|,D!u|8!u5-3AO!#Di,:f7O2S3E!s=&!u,&F!xb-!#6x'!#Ei$S3GO2S3H!ug'CQ3G!s`&S3I!ue1C!|m+3C!wD+3HQ3I!w-'J!uu;<f!xl&K!s,%L!uu&?!uu0=f:O2S3M!uu,N!uu8H!ug,<f9O2Q3K!u&+O!~}'!u&%MO2S3P!u,'M!sK&Q!xm6=!#F5$S3RO2S3S!v/'MQ3R!t'+TO2S3!s0$VO2S3W!ue;>f:!sr%X!s,%Y!ue&A!ue0?f<O2S3Z!ue,[!}d6pQ3PQ3V!#E/$3QQ3U!#E/$3SQ3T!#E/+S3\f6O!#Df%!#D;$!#Da+!#D/1!#DU&1!#DU&!#DO33]Q3]!#DO+!vK+Z!xq+2Z!#6`72pO2S3^!zR+2ZQ!s4%!#6Z+3_!vU:Q2q!#\b'2S3`!#6i6Q1I!#6j/3a!#8{7~!#E+%9Q1bf8f7f0O3S3bO2S3cQ2Qf9!s;&4S3d!#D\$9Q1_!s;$1O3S3eO2S3fQ2U!sP&1O4S3g!#Db'2Wf9Q3eg01jLS3hf9Q3bO2O3S3!#7g23hf:Q!#AZ$O2S3j!#957!#FQ'!#aq$!uR+k!uR7!tM%4f1Q3h!#:l%3S3l!tF55!#<f'3mQ!#:&2!#E`39f6Q1Df8f7g03S:!yo$2S3n!#E^14f6Q3n!#E^%=1n!yF$=!#EN%!sZ$!#EL&1!#EO&J!#E3@!#3',Q!#d@%!uH$o!u1%pO!#E-+!s3%!y`-!#L#$!#F<$Wg03TQS3rQ1=g03U1S3sf<!vk,tQ3pO3!}h;=Q1bf<f;!wI%!t-'u!#:J+cO1S3v!#EC$g03VBS3w!s1&^S3xf1O1Q3sf>f3O2S3yQ2eO4O2S3z!x/3O!#EZ'!#fC$f!v$67!#DY%3{!#8'+dQ!s4%!uu-|!uu/Q!up$Q3s!#f8'1Q3{!uh=8!#?8&}!s,%~!#=-5|!v]+40!#H6%!ul$Q!ug,!#]y$41!ug&!ud3S42O2S43!#F%41If1O2S44!#F%0!#g,$mQ1KQ!#E@'1k!#E@345!ur,3tQ2s!u_%!#E8'!#?D/Q1@f>f=!#7@$<!|?$46f5!|y-47Q!wp8!u/+!#EL-!#e|$t!w~66!sw%S4!#?s+1rQ48!u229!w~9;!#eb%1S4:Q48!x%43{!se%;!#D&5z!uA,<!wp:=f!sd$=!zY'4>!ug5S4?Q4!s<&Q1KQ!ty;6!ty,@!ty+!tg'Q!tQ<!#f+$4A!yC+S4B!tQ5CQ1KQ!{C/3t!{0+!ze'Q40!wx6S4DO2S4E!u7&4?Q1yQ3|Q4DQ43Q!|>84=!|8%}!|8=9!#F@%4F!s,%G!wF&<!#7k/:f6O2S4H!wO,I!u|:?f4O2!|>:Q1yQ!#hw%!#hl,4F!yf,|!s4&!#F[&4J!zV'}Q4JO2S4K!u]71!u]$4F!u]=:!#F~%4L!s,%M!u]&!#Ey,24!uT,N!uT:;f5O2S4O!uW:O2!uV'SQ4H!#?&14L!u^+4H!s4&!u^+P!v:$!zI4@!t>%Q!uV$!#F],!#H>$4RO3S4S!uj;<!#G+%4T!s,%U!uj&!#En,29!uj,V!uj:Bf7O2S4W!uj8S4X!wh&!#ig$!#kH-4R!ug+24!s4&!#I'$4Y!s,%Z!x;7O!x;%!uR$[!}1$!u/&Q!tq<=!tq%\!tq:]!w`$!vG==!#I7%4^!s,%_!vG&@!vG-=!vG,`!tT:Cf8!{a:Q1y!#j5/4^O2S4a!v;'9!s7$!#HU$4bO2S4c!vs'!#k_&4c!ti%d!vP7\!vP%^!{e=>!#Iv%4e!s,%f!uX&!#I&,2?!uX,g!~;<9O2S4h!{e=!u\0e!xn,=!s4&!uY$iO2S4j!#Nv5?!#Jy%4kO2S4l!sc'?Q4k!sc+m!v9'A!s+$BQ1KQ4lQ4mO2S4nO2S4oO2S4p!vG7h!vG%k!vG=@!#i}$S4q!s,%r!vG&C!vG-D!vG,s!vG:Af;O2S4t!vG=!uT,CQ4q!uT+u!#<y%!#l|$!#lq-!tq+Af!#9A%vO2S4w!sm'DQ4v!sm+xO2S4yO2S4zO2S4{!v'7t!v'%vO3S4|!v-;Bf=O!#=q'}!v'&E!#8j/Cf?!#?S-~!|+<=!|+:S50O2!#m{%4zf7!#m{%4y!#Or$4wQ4x!#Or,51!s<$|Q50f5f!s:$pB0122!#P#1!s<%6f2!#P712!#P7JQ4C!#<Q&2Q4E!#<Q9A!#<Q/!#<-&Q!#;g;:!#;gD!#;<$!#;173y!#;1/!#:f&Q!#:P84Q!#:G?!#9l$4[Q4]!t?$Z!s+$SQ4X!za%!#6|$!#5d%Q!#5N;>!#5NB!#4}$!#4j8W!#4j/!#4G&Q!#41;Df9O2S52!#41?!#3c$!~t$!tH$!~k752!~k0!~H'Q!~2<F!~2$53!~2@!}w%!}#853!}#,54!tB$!|_&Q!|C<H!|C>5O2Q!{r%54Q55!{r~125!#X}-!#v=$!#v2%!#4J,44O2S56!#8C'1JQ!s4%!#J<+57!v7,4:Q56!#70;Q1j!#P6$!s^%8!#4%%:!#Li2=!#z]$=f;O2O3S59!#k5/5:Q!#J$6Q4C!#w@21O3S5!xO$<Q!#w>'1O4S5=O6Q2TQ!#vT,!#vI&3hf;Q!s[%>O3S5?!uS1>!#LS4hf<Q!#US$O2S5@!uK7f=Q1_f<f;f4!#Y#/5A!uA9!#w6+3h!#Nb$S5BO3S5C!t\-@Q5B!t\7!#T:%O2S5DQ!#Ku4!#wy@W>!#wy'5E!#wy55EO!#YA$>1k!y\$>!s+$!#YG&!#wo'G!s%$!#c_+!u:%!#;A%f0!#Gm%!u1%P!$9I$!u7$!v9%!vb&!#\c%!sb%GO1g00b3!$@1$5H!vU5S5I!t>,!s6$!#K0$Pf1!t>23!t>,2!t>-9Q5GO1Q!t&5S5KO2S5L!s<%S5MQ5MQ5IQ1yQ5JQ5KQ5LQ!t;+2!t;24!t;,3!t;-:!t;;!#Az$f!#mF$S5N!sp,5!sp,4!sp-;!sp9S5!~+,f4!yl%5NQ5O!sa$!s~/6!s~,5!s~-<!s~9!xE$!s{$!~g$!th%!t{&P!s{,7!s{,6!s{-=!t{;QO2!#>Z$5PQ5Q!#>Z&!#4x/0!#f};5RQ5R!#4~$5IQ5IO2S5SeQ5S!#ak>XU!#ak%5T!#ak55T!{P&?2hi!t5$?i2@2lo!s2$@!#ar&!xW%!#zm,!zk$U!#[j,S!{e+V!}q%g00<OS5WQ2sf1O2Q1Q!$=_$KQ!sH'Q5W!#C5+5!zb%!sQ+S5XO2S5Y!#[/2!t6$!uE$Z!sl6!#Rg%!u'%!t?$S5[Q5Y!{9'\Q5\Q5[!{9$VQ5XQ5Y!t]96!{+%f2!so&!tM$!tJ$3!xS&!sV17!zj%!sD%QO3!xH%!x6;]Q5!#l5+!u?55U!u90Q5[!#jV21!uQ%^!#jS+1!$0-$!sx;^!sx8!yK<Yl!yK'_!yK7_!yK&A1m!uI$Ai2B1x!s1$B!yI1G!#b8/2O2S5`!yL-Pf2!#az%P!y>&!|{+2Q3!ye$aQ1PQ31!yr%bO2S5c!y&3Pf1Q2j!sl&j!#^B$S5dQ5c!xf'eQ5eQ5d!xf$aQ5bQ5cQ!t$&8!xR%pQ1Pf4!#yN%PQ3>!#o6$!x4?fQ5f!#?D+!tS$!w3%`O2S5g!so%5g!t^%Q5dO2eQ2_!#=:+2!wy-!se%`!u:&`!sZ0!#:f;1nO!#:f+h!#:f6h!wo$!~6%!~0%!wk&!$3R6!$36-!$2:%1Q5F!#AJ$!$5L+2S5i!#W$,!#kh&4!#kh&Q1Zg00JIS5jg03[CS5k!u3+!#>m'f4!|o+4g00JiS5l!#6&,!#60&Ai2C1d!s1$!#{,%!$&j%!tg'5i!$#;%ZQ5jQ!t87Q3:!t9,Q!t49!t/%S5mO2S5n!#j31!$1+-!$/p%!tL-!v#$!#;9+!tS;1HQ46f6!#3$$!tZFO2Q!tW+!{N'!$-|%!uq/1!tD6!#Br,33!t=2S5o!t@=S5pQ5n!|A'qQ5qQ5pQ!$//$5mQ5n!wC7>!tP6!#eX,3E!ugJQ1y!$-4$Q1KQ!$-5%!t6/A!t66!#d1,3C!vwM35Q!$,Q$3=Q!$+j$!$+O%!t>/K!t>6!#b],3M!t>N=Q!$'r$3HQ!$'C$!$&p%!t>/X!t>6!#]z,3Z!t>NHQ!$&N$!$%@%!zl3!#[t$<!}d+!tC1C!#II/Af>!zrLQ!$$zo5rQ5r!#6]'!$$+%!uA6!$Z\%!uB8!#N205!$T~$!}7MpO2eQ3cQ3dO6Q3fQ!$#Q,3!{p5h!#{p+!#zL%!t^A!#ME+5O3!tfO1KQ!$#?%!tM1!$9C%Q!~B?!#>5@\C!#>5&s!#>56s!#9D+!$#B7!$En05!#yz$5t!#9L$g036<S5!$K0%!#fa/Q1bf=f<!vU'S5vO2Q1Hf>Q1_!s?$!$Du$5wO!#TO&5w!se6!$eH%S5x!#@{$O2Q!t='!$:&$4O2S5y!s`&!$Z]$!s?%!s\$zO2S5{!t/'z!t/,!$@x'Q5yO2S5|O2S5}!#8t/!ug'1O2S5~!#<5%!tK-Q46!tL$60Q5v!#Bi&!u~&5xO2Q6!t~&}!#}$45!tn%61!#9}%!s}+60!#Ar%!t,$!sJ$2!v@+62!t#91!t#00O2S63!t#7!|l'46!|l+!t+1!tI$!t+6p!w;08!xr$64!sw'{!w;'8!vJ$65!sy,5!w8,8!x,%O2Q64!xA$66Q5!$/Q%S67Q67Q66g03]ZQ5{Q5|Q5}Q5{g03^6!tI,:f5O2S68!x^'!}I&H!}V$2S69O2S6:!tL'9!tL,:!#VY&Q68O2S6;f0O!#4n%Q5|g03^PQ6:Q!s>/f0O!#4p$5S6<Q6<!#Nc%!v#'5t!t+&6!z3%5~!{0,~!sA'!}s&t!tH%6!#Ii%!#B>'0O3S6=O2Q2Q!{T$;!$SB&!sJ-2O3S6>!sJ/!$S='!#3s'!#JY$6?Q2U!sJ&1!sJ4!}?$S6@!sJ,3!#F&&!y;,@Q3hf=Q6>!u#%?!x8,?!s@&=!s@%@!uO%!s_+4Q3h!$#Z$O2Q!xp1!s?$0!xh-!#4^3=f:Q1Df<f;g02PPf3!#FI%4S6A!#4b18f:Q6A!#Kq%D2n!za%Di2E2a!s2%Ei2F2n!$Yk$Fi2G2a!s2%G!s},!#5+&G!$5N53qQ1GQ!$3U&Q!$3N&Q2bQ1<!|E%S6B!#XH4!$%}$!$%l0!sN3S6CO2S6D!~n2!$0f-45Q!$0&,Q47Q!t;6!sh+!#Dt&49Q!$+C7!u'%!#_9$6EO3S6F!sq1S6GQ6D!};'HQ6HQ6G!#m}%6CQ6D!uL&!#m_4!t%%!x>%!#Y[1!#mL1!#m-6!sd%5!sd5O!#ly,26Q4YQ!#ly%!#|g6!sl%7!sl8!#~9/T!zN+28!s4&U!zO$1yQ4aQ4bQ!#m$%!#lb6!t4%9!t484aQ4iQ1pQ4pQ!#k}7!sc%;!vE7pQ2AQ4o!$be%BQ4n!#sh%lQ4m!#sh+!#B]m6IQ6I!#WJ+7Q1GQ!#iB&Q5:Q6E!z%5GO2eQ5<Q!#hG55?!sg$!#g^%Q5A!sg71KQ5C!sN$DQ!z<3!#fO@^j!#Rg'6J!#Rg56J!~e&H1c!uW$!$eU$!#fO3!#Rl?2ag00dAS6!#hk$>Q2dQ5HO3O1!u>5!#M@$2kQ!sS,m!sS6S6LO2S6M!#Q%C2v!sp-w!tE9!sm+!#P?02{!sa-|!sa&S6N!~<3OQ6M!~<'PQ6PQ6O!#Oc%6LQ6M!uI&32!st,34!tW6!#O/539!sZ-;!u39!#NS:3B!sb-D!sb:!#Mw93L!sb-N!sb:!#MC03Y!sY-[!uU7!#LSo6QQ6Q!#LS13`!tQ-a!xY:O!#KaB3j!sl-k!zf<!#Jg$3mQ!x~3!#JG@`A!#JG%6R!#JG56R!#JG9i2I1en0112>000:3112;12:1292!s1%=!s9&=12>2112@12?2112I12A3!s-%!s9';12=4112G12F12E12D!sb,H!sG'i2J2E'pB212Ji2K1K!t\$Ki2L1M!s1$L!s+$Ii2M1J!s1$Mi2N1E!s1$No").
Qed.

Lemma know_ok_ksubst : forall E J e M k,
  know_ok SEGS E M (map (ksubst J e) k) <-> know_ok SEGS (upd E J (edenot E e)) M k.
Proof using .
  intros E J e M k. unfold know_ok. induction k as [|K k IH]; [split; intros; constructor|].
  cbn [map]. split; intros H; inversion H; subst; constructor; try (apply IH; assumption);
    apply (kentry_ok_ksubst E J e M K); assumption.
Qed.

Lemma inst_allowA : forall E J e inv, allowA E (inst inv J e) = allowA (upd E J (edenot E e)) inv.
Proof using .
  intros E J e inv. unfold allowA, inst. cbn [a_vis a_ghost]. rewrite <- map_app, flat_map_concat_map, flat_map_concat_map, map_map.
  f_equal. apply map_ext. intros [b n]. unfold allow1, psubst, sh_lo, sh_hi, uE. cbn [fst snd]. rewrite !esubst_denot. reflexivity.
Qed.

Lemma existsb_map' : forall {X Y} (f : Y -> bool) (g : X -> Y) l, existsb f (map g l) = existsb (fun x => f (g x)) l.
Proof using . intros X Y f g l. induction l as [|x l IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

Lemma inst_in_allow : forall E J e inv, in_allow E (inst inv J e) = in_allow (upd E J (edenot E e)) inv.
Proof using .
  intros E J e inv. apply functional_extensionality. intros z. unfold in_allow, in_vis, in_sh, inst. cbn [a_vis].
  rewrite !existsb_map'. f_equal; f_equal; apply functional_extensionality; intros [b n];
    unfold psubst, sh_lo, sh_hi, uE; cbn [fst snd]; rewrite !esubst_denot; reflexivity.
Qed.

Lemma inst_in_ghost : forall E J e inv, in_ghost E (inst inv J e) = in_ghost (upd E J (edenot E e)) inv.
Proof using .
  intros E J e inv. apply functional_extensionality. intros z. unfold in_ghost, inst. cbn [a_ghost].
  induction (a_ghost inv) as [|[b n] l IH]; [reflexivity|]. cbn [map existsb fst snd psubst].
  unfold uE in *. cbn [fst snd]. rewrite !esubst_denot, IH. reflexivity.
Qed.

Lemma inst_hid : forall E J e inv model, (nx0 <= J)%nat ->
  hid E (inst inv J e) model = hid (upd E J (edenot E e)) inv model.
Proof using argH_agree.
  intros E J e inv model HJ. apply functional_extensionality. intros a. unfold hid, vis.
  rewrite inst_in_allow. rewrite (argH_agree E (upd E J (edenot E e)) a); [|eapply env_agree_le; [apply upd_agree | exact HJ]].
  unfold inst. cbn [a_maps]. reflexivity.
Qed.

Lemma inst_maps : forall E J e inv, map (amap_den E) (a_maps (inst inv J e)) = map (amap_den (upd E J (edenot E e))) (a_maps inv).
Proof using .
  intros. unfold inst. cbn [a_maps]. rewrite map_map. apply map_ext. intros m. unfold amap_den, msubst. cbn [am_base am_len].
  rewrite !esubst_denot. reflexivity.
Qed.

Lemma maps_match_msubst : forall E J e ms l,
  maps_match E (map (msubst J e) ms) l <-> maps_match (upd E J (edenot E e)) ms l.
Proof using .
  intros E J e ms. induction ms as [|m ms IH]; intros l; cbn [maps_match map]; [tauto|].
  unfold is_fog, msubst, uE, amap_den. cbn [am_kind am_base am_len]. rewrite !esubst_denot.
  destruct (is_tok_kind (am_kind m)).
  - split; (intros [HM|(iv & l' & -> & Hsz & HM)]; [left; apply IH; exact HM | right; exists iv, l'; split; [reflexivity|]; split; [exact Hsz | apply IH; exact HM]]).
  - split; (intros (l' & -> & HM); exists l'; split; [reflexivity | apply IH; exact HM]).
Qed.

Lemma holes_msubst : forall E J e y l ms,
  Forall (hole_ok E y l) (map (msubst J e) ms) <-> Forall (hole_ok (upd E J (edenot E e)) y l) ms.
Proof using .
  ltac2:(KReplay.run1z (kr_t_AsanPlanSound ()) [] "##a$p%1p%2p'2g0000g00PFg001Dg0040g00B<S10g004hg01[Vg009Rg00:0S11Q!s%1g00:UO1!s$/S12O1S13Q13O2S14O1Q10g03aXS15O1g01RbQ15Q10Q!s6%3A7S16g03bjS17Q15g03cKS18f6f3f2O3S19g03djS1:!s_$5g03eFS1;f5f4O2f0O4O3Q!sa$Q18g03?\S1<f6f5g00;:S1=f6f4O2O3!sv'>f0O3O2i202mspB0120g00@US1?!sn+f5f2f1O3S1@g00A0S1A!u#$O3S1B!sL'>Q!s<+pB1000!se+Q1<f5f4Q1=f5f3!tK$!su$!sW,S1C!sT'9!sm5Bg03fXS1D!t6%O2pB0!s?$CQ!s:&9!s:'O4Q16!sq'@Q!vD'Q1;f4f3O2!t'+!vE$CO2e!wF-!sa-8f7!sW$3!si06f5!w&4Q1<f7f6Q1=f7f5!uS$!s_$!vu%!sy08!wk$3S1Eg00[hS1F!s~&7f6!wS%G!t=07f6O2S1Hf1O4S1IO3O3g0079S1J!su+Q1GO4S1K!t4'EQ1IO3S1LO2O2g03g9S1Mp-0Q!ym$h3S1N!t_,9!uH$3S1OQ!tZ+8f7f3O3S1P!tZ08f7O2f2O4S1QO!v6$J!sh+Q1PO4S1R!t#'OQ1QO3S1SO2S1Tf!xw19f8Q1=f9f7O!ui$U!tR'V!tR%!zV%O3S1WQ1Wg03hdS1X!u8$WO2O9i215lemma!zj$1g03iPS1Y!us'GQ1I!xs0!tC$8f7Q1=f8f6!tC%Z!wP'[!tC&!{E&\O3S1]!uR%Q!sL%!uj%^!su'[!sO%_!v}&j4!vz+jo!s1+kaO3Q1TQ1W!sq'!u\$f3O4S1`!sq'V!xb%aO2S1bf0O7!uH%Q!uC&[!tc$!uA%LQ1_O2Q!x8'Q1N!t,$JQ1RQ1a!tX$lSp-0!s%%i221BpB1122!t^%mN!s?%!sa$6O4Q1Jg03n5S1cQ1Rg03ngS1d!u5+oZ!s1'40PO3S1eQ1RO4Q1SQ1af0O;Q1b!s%$!w]%bO2O9!u2%f0g00MRS1fQ13Q1=Q1Zg041@S1gf2O1O2!s=$6g004NS1hg00JIS1ig042SS1jg043hS1kf3O1g045;S1lO2g00JiS1mO3S1n!uk$4g046NS1oQ14f0f7O3S1pg036<S1qg007TS1rg00TgS1sg008hS1tQ12g01U8!tQ$3f1O3O2S1uQ!s@+U!s@/O2S1v!sB%f!sO$wO2Q1rQ1sQ1w!s>%Q1=f<g03ImS1xf;f:g046eS1yf6O!sj&O2Q1uO2O2!#4y$i232iv!w`$3Q1q!sv'!t3$1O2S1z!t$,:Q1x!|;%yf4!sv,g0487S1{!t\$f7Q1z!s>%!#6&&!v?&Q1p!t/'v!sz+Q1<f<f;!u-$f:!{p%|Q1g!t~$!uh$}O2S1~!tf'}!s`-|Q!uN&!t<$S20!uO0!uI8!t@&:f9!uF$f8!t@$21Q1g!uH$!sn$2!sR,21!ub'!vX&!u[+2!sQ$3!t>,S24O2i241b!z6$4Q!z/-Q1y!z&/!v14!uU/w!wg2!u>322!w#$!tY%!tO/Q24O2!tJ%g03K?S25!}\$a!tn'6Q1_Q1S!w]'6Q1hQ1iQ1jQ1kf2O1Q1lO2Q1m!#6H%4Q!{3'6O3S27!x'9;f:Q1=f;f9!vi%8Q1gf5!vi'9!z`+29!vt-!yX$5!x$,:!x$JUQ1gf3!t'';!s@1y!s@'!wn-6Q2;O!zK-S2<Q2<O2Q26Q1a!#9l+:f7f6!#<H19f8O2f3O4!#>4&S2=Q1?!vT04!vT>8O3!vQ9=f<Q1=f=f;!vQ%>Q1gf7!uL'?!vQ,?!vQ->Q1y!sK'O2S2@!vQ=2:!uv+8Q29!uv1A!u605!u6/S2B!u929!u9;>f=Q1=f>f<!u9%CQ1gf8!u9'D!u9,D!u9-CQ1y!sK'O2S2E!u9>0!u9+9Q1}!sX'F!sQ+!uB$GQ2GQ2AQ2Bf1f0O1Q2FQ25!u7/:!u7;?f>Q1=f?f=!u7%HQ1gf9!u7'I!u7,I!u7-HQ1y!sK'O2S2J!u76S2K!u:'@!u:+:Q2?!sY%LQ1JQ2KQ2LO2Q!sQ,E!sQ+;Q2DO!#=_$]Z!sB$J!sB$S2MQ1rf<Q2IO2S2N!wp2<!u_;Af@Q1=fAf?!u_%OQ1gf;!u_'P!u_,P!u_-OQ1y!sK'!#4=;2MQ2N!sF$2M!{~$!t\,=!t\;BfAQ1=fBf@!t\%QQ1gf<!t\'R!t\,R!t\-QQ1y!sK'!t\8S2S!#868@f?Q1=f@f>!t=%TQ1gf:!t='U!t2-TQ1y!s@'!#3F%S2VQ1rf=Q2UO2S2WO2S2Xf2g03^6Q2VQ2Wf0O3O4i252H3pB0125Q2NQ1?Q2SQ!sQ'P!sQ/!sK%f0O6i262H!s6%6i272H1!s2$7f0O5pB2125i282H!#7v$8!sB%S2YQ2YO4i292H0!s:$9i2:1H!s1$:f0O5Q1=f8Q1x!#Iu$!#9k$3S2Z!yf$K\S2[f8!sB/4O6!sY1g!sY'\O2Q!sT,g!sT,!#9,/g049FS2]Q2\Q2Z!#9>%O3!#5l5!#966f;Q1gQ2]Q1x!#=%$!#90$3!s6+y!s6'k!s/%S2^!x''_!yB,_!sw0yQ!sK'O2!#9MG!tG$!tT&8f7!#9Y&3!s6+y!s6'k!s/%S2`!tT'a!sl0yQ!s@'O!#9y/aO!#AF-2<O2e!vf$KQ1^O2S2beQ2b!s8$RQ1`O!#G{1J!#:?'!#:4%f4O3O4S2c!#Jn+21!#:_$f3O3S2dO2!#I[%!s>%f4O4S2eQ2dO2S2fQ1cQ2cQ2ef0Q2dQ2dQ!#H7&Q1!sK$4O6Q2fQ2f!#Gu%2f!#Gu-Q25Q1SQ2d!#7,&gQ2=!sc$bQ1bO2Q2g!sz$!#<J&!#Ng$!#<J0:f9O2f4!#<J+!s{$!sR&!sG&f5O3O4Q18Q1|!um$6O4S2h!tD'i!uV$8!z`$5O4S2jQ18f!#O3%;f;f:f6!}&%1!#@}&JQ2j!vR-!sb$O3!vm$2S2kQ2kO2Q2iQ2hQ18f=!zB%;f<f;f7!sq/?!v|'>!tv$7O4!s|-!s:$O3!tK$2S2l!sR'C!ta$8O4S2m!sU-!s=$O3f7O3S2nO2S2o!uX'pQ2pQ2lQ25Q2mQ2nQ2oQ!sb0Hf<f;O3f8O3f3f1O1Q18f@!#?F$;f?f>f:O3O4f6!sB%!wW'Af>!#7H$!wW-@f?O2f:O4O3!sU'8Q2Q!sk$<O4f9!si0Q1<fCfBQ1=fCfAO2O3!sg$3!#9}$?!sH&DfCQ1=fDfB!#6|$qfAf@f>!vL0!s:$O3f=O3f1f0O4pB2127!s+$9!s+$8!#5e&;2H5!zB$;!#65$!#6%$0125S2rQ2r!#6]%!#6'%f2!sD&!zv%:f1O5O2i2<1X!sw$<!}]'!#TD'E!v/-HQ1\!#YI$]O2ei2=2I!#6d$=!s+$0i2>1m!s1$>!tU+0i2?1l!s1$?i2@1y!s1$@i2A1e!s1$Ai2B1J!s1$Bi2C1E!s1$Co").
Qed.

Lemma regs_ok_inst : forall E J e sr R,
  regs_ok E (map (esubst J e) sr) R <-> regs_ok (upd E J (edenot E e)) sr R.
Proof using .
  intros E J e sr R. unfold regs_ok, sr_get.
  assert (G : forall r, edenot E (if bv_eqb r 0 then ELit 0 else nth (ridx r) (map (esubst J e) sr) (ELit 0))
                     = edenot (upd E J (edenot E e)) (if bv_eqb r 0 then ELit 0 else nth (ridx r) sr (ELit 0))).
  { intros r. destruct (bv_eqb r 0); [reflexivity|].
    replace (ELit 0) with (esubst J e (ELit 0)) at 1 by reflexivity. rewrite map_nth. apply esubst_denot. }
  split; intros H r; [rewrite <- G | rewrite G]; apply H.
Qed.

Lemma fds_ok_inst : forall E J e f model, fds_ok E (fsubst J e f) model <-> fds_ok (upd E J (edenot E e)) f model.
Proof using .
  ltac2:(KReplay.run1z (kr_t_AsanPlanSound ()) [] "##CFp%1p%2p'2g0000g00PFS10g001DS11g04:XS12g02<OQ12g03A7S13g04;iS14f5g04=GS15f4f3f0O3f1O3Q14g03?\S16f5f4g00;:S17f5f3O2O3f0f1O3O2f1g00@US18g004NS19g00B<S1:g004hg01[VS1;g009RS1<g00:0S1=Q!s%1g00:US1>O1O1O1S1?!s/'@O1S1AO1S1Bg04>YO2O1S1Cg04?QS1Df0O1g04@ES1EO3S1FQ19Q1CQ1Df1O1Q1EO3pB1000S1GQ1GQ1Ff0i201HpB0120S1HQ1HO4Q13Q14f4Q15f3f2g04AdS1IO!v'$Q14Q16f4f3Q17f4f2O2O3S1JQ1If0O3O2eQ10Q11Q11g00MRS1KQ1BQ17Q16f:f9Q17f:f8!s\%Lf0O2!sE$3g008NS1Mg04C5S1NQ1NQ1MQ1:Q1;Q1<Q!u{,OQ1Og0079S1P!uW,9!uq$CeS1Qg04EAS1Rf1!tl$!x+$PQ19g01bJQ1OO1S1Sg04F9S1Tg04FnS1Uf9O1f1O2g01g9Q1Of0O2S1VO3S1W!se'040S1Xg008hS1YQ1AQ17f=g03ImS1Zf<f;f4O3O2O2S1[g04GaS1\f0!tP&g007TS1]Q!sa$f!sL$^Q1[O2Q!z\$ZLg00dZg00=iS1_Q!y,4!s%1@!v-%!s$3g03DR!tB$2g00=LQ!sp&!yc$!s3%g00XNS1`!s>$`!sA&!s$&!td$a!vu$Og03U1S1bf?g04I=S1cf7f1O2S1dO2g04IT!w$%S1e!yo'i211jpB1121S1fO2!s$%i221c!yz$!s3$31p!s3$3O2!xQ$!xZ+O!s%$!xC1Q1QQ1Rf1!yX&=f<!w;$f;!yX%gf3O2S1h!xV%S1i!sf$!wx&Q1XQ!wn'Q1gf4!uU%jQ!w\'S1k!sP$!wZ&Q1hO2S1lQ1jO2S1m!{0$!v'&Q1bQ16f?f>Q17f?f=O2O3Q1dO2Q!uu,!up%!um'!uh'!uc'S1nO2i241b!s8$4Q!|%,Lf1!{o'!v1:!uO5^Q!ys-!u:$lQ1^O2Q!w?,!tP3Q1n!s3&4Q18!wCB8!wC4<f;Q17f<f:!wC%o!xl%p!wC'q!sf'SQ1TQ1Uf8!|b%Q!|V%r!w\7of!|?&s!w\-t!w\1pO2Q1sO2S1u!wY2f>Q1cf6!zT%v!wR6S1w!wU=x!w2F!y7%m!vs>!#6Q&yQ1yQ1xf0!#6L&zQ1z!#6L%!t8;!vP%!v7%!uk%u!z36>f=Q17f>f<!z3%!u_9{!to;O2eQ17f:Q1Zf9f8!#:H$g03K\S1|f:!s:&4O6!sL00O!yG$!sG'0!sG%3!yKPf<Q1Zf;f:f!yF$}O!#76-!x},g01VkS1~!sU,3O3O2S20!{I4!sJ$}O2Q20O2Q!xK=!w6F!zG%~!zA&S21!t;5Q!{I%Q2!{'$!w#A3Q14f:Q15f9f8g04K1f2f1f0O3S22O3f6!#<&%LQ22f6O3O2ei251o!sk$5i261l!s1$6i271k!s1$7!sh'!}c$!w%'0!w%$g04LBS23!|?$24!#>$1QQ!s@%!zZ&25Q25Q24!zZ+26Q26!#>$6M:S27!#>$,JQ27!#=n%i281ai293leni2:3offn011280003013112712912:01i2;5mode!uI%;i2<1f!s1$<i2=1e!s1$=i2>1J!s1$>i2?1E!s1$?o").
Qed.

Lemma cs_ok_inst : forall E J e inv R FULL model, (nx0 <= J)%nat -> s_log (a_ss inv) = [] ->
  cs_ok E (inst inv J e) R FULL model <-> cs_ok (upd E J (edenot E e)) inv R FULL model.
Proof using SINV_agree argH_agree.
  intros E J e inv R FULL model HJ Hlog.
  pose proof (inst_hid E J e inv model HJ) as HH. pose proof (inst_allowA E J e inv) as HA. pose proof (inst_maps E J e inv) as HM.
  pose proof (inst_in_ghost E J e inv) as HG.
  assert (AG : env_agree nx0 E (upd E J (edenot E e))) by (eapply env_agree_le; [apply upd_agree | exact HJ]).
  split; intros HC; destruct HC; constructor;
    cbn [inst a_ss s_regs s_log s_know kn a_maps a_totsz a_ylo a_eager a_vis a_ghost a_abytes a_brk a_fd a_tidset mk_ss] in *;
    rewrite <- ?HA, <- ?HM; try assumption.
  - apply regs_ok_inst. assumption.
  - unfold Mr. rewrite <- HH. apply know_ok_ksubst. exact co_know0.
  - apply fds_ok_inst. assumption.
  - apply (proj1 (maps_match_msubst E J e _ _)). assumption.
  - apply (proj1 (holes_msubst E J e _ _ _)). assumption.
  -   apply Forall_forall. intros m Hin Hk.
    pose proof (proj1 (Forall_forall _ _) co_none0 (msubst J e m) ltac:(apply in_map; exact Hin) Hk) as X.
    unfold amap_den, msubst in X |- *. cbn [am_base am_len am_kind] in X. rewrite !esubst_denot in X. exact X.
  - apply Forall_forall. intros m Hin Hk a Ha.
    pose proof (proj1 (Forall_forall _ _) co_kinds0 (msubst J e m) ltac:(apply in_map; exact Hin) Hk a) as X.
    unfold msubst in X. cbn [am_base am_len] in X. rewrite !esubst_denot in X. exact (X Ha).
  - rewrite <- esubst_denot. assumption.
  - intros a. unfold Mr in *. rewrite <- HH. first [rewrite HG | rewrite <- HG]. exact (co_zero0 a).
  - eapply SINV_agree; [exact AG | assumption].
  - intros E2 Hag2. apply co_isp0. eapply env_agree_trans; [exact AG | exact Hag2].
  - intros a Ha. apply co_argh0. rewrite (argH_agree E (upd E J (edenot E e)) a AG). exact Ha.
  - apply regs_ok_inst. assumption.
  - reflexivity.
  - unfold Mr in *. rewrite HH. apply know_ok_ksubst. assumption.
  - apply fds_ok_inst. assumption.
  - apply (proj2 (maps_match_msubst E J e _ _)). assumption.
  - apply (proj2 (holes_msubst E J e _ _ _)). assumption.
  - apply Forall_forall. intros m' Hin Hk. apply in_map_iff in Hin as [m [<- Hin]].
    pose proof (proj1 (Forall_forall _ _) co_none0 m Hin Hk) as X.
    unfold amap_den, msubst. cbn [am_base am_len am_kind]. rewrite !esubst_denot. exact X.
  - apply Forall_forall. intros m' Hin Hk a Ha. apply in_map_iff in Hin as [m [<- Hin]].
    unfold msubst in Ha, Hk. cbn [am_base am_len am_kind] in Ha, Hk. rewrite !esubst_denot in Ha.
    exact (proj1 (Forall_forall _ _) co_kinds0 m Hin Hk a Ha).
  - rewrite esubst_denot. assumption.
  - rewrite HA. assumption.
  - rewrite HA. assumption.
  - intros a. unfold Mr in *. rewrite HH. first [rewrite <- HG | rewrite HG]. exact (co_zero0 a).
  - eapply SINV_agree; [|eassumption]. destruct AG as [AG1 AG2]. split; [intros n Hn; symmetry; apply AG1; exact Hn | symmetry; exact AG2].
  - intros E2 Hag2. apply co_isp0. eapply env_agree_trans; [apply env_agree_sym; exact AG | exact Hag2].
  - intros a Ha. apply co_argh0. rewrite <- (argH_agree E (upd E J (edenot E e)) a AG). exact Ha.
Qed.

Lemma kentry_eqb_h_sound : forall E M k X K,
  know_ok SEGS E M k -> kentry_ok SEGS E M X -> kentry_eqb_h X K = true -> kflat_h k K = true -> kentry_ok SEGS E M K.
Proof using .
  intros E M k X K HK HX Heq Hfl. unfold kentry_eqb_h in Heq. apply orb_prop in Heq as [Heq|Heq].
  { apply kentry_eqb_eq in Heq. subst. exact HX. }
  assert (SAD : forall b o b' o' n ne, saddr_eqb_h (SA b o) (SA b' o') = true -> flat E (SA b o) n ->
            flat_x k b' o' ne = true -> estart E (SA b' o') = estart E (SA b o)).
  { intros b o b' o' n ne Hs Hf Hf'. unfold saddr_eqb_h in Hs. cbn [a_base a_off] in *.
    apply orb_prop in Hs as [Hs|Hs]; [apply saddr_eqb_eq in Hs; injection Hs as -> ->; reflexivity|].
    apply expr_eqb_eq in Hs. apply (f_equal (fun x => bv_unsigned (edenot E x))) in Hs.
    unfold eaddz in Hs. rewrite !mkAlu_denot, !u_add64 in Hs. cbn [edenot] in Hs. rewrite !u_lit64 in Hs.
    pose proof (flat_x_sound E M k b' o' ne HK Hf') as (F1 & F2 & F3). pose proof (u64_range (edenot E ne)).
    unfold flat, estart in *; cbn [a_base a_off] in *.
    pose proof (u64_range (edenot E b)). pose proof (u64_range (edenot E b')). unfold two64 in Hs.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    assert (E1 : (bv_unsigned (edenot E b) + o mod 2 ^ 64) mod 2 ^ 64 = bv_unsigned (edenot E b) + o) by (rewrite Zplus_mod_idemp_r; apply Z.mod_small; lia).
    assert (E2 : (bv_unsigned (edenot E b') + o' mod 2 ^ 64) mod 2 ^ 64 = bv_unsigned (edenot E b') + o') by (rewrite Zplus_mod_idemp_r; apply Z.mod_small; lia).
    lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
  assert (AD : forall a a', estart E a' = estart E a -> adenot E a' = adenot E a).
  { intros [b o] [b' o'] He. unfold adenot, estart, v_addi in *. cbn [a_base a_off] in *. apply bv_eq. rewrite !Z_to_bv_unsigned. rewrite He. reflexivity. }
  destruct X as [[b o] w v|[b o] n|[b o] n kk| | | |[b o] n| |[b o] n c|[b o] n];
    destruct K as [[b' o'] w' v'|[b' o'] n'|[b' o'] n' kk'| | | |[b' o'] n'| |[b' o'] n' c'|[b' o'] n']; try discriminate;
    repeat match type of Heq with (_ && _)%bool = true => apply andb_prop in Heq as [Heq ?X] end;
    cbn [kentry_ok kflat_h] in *.
  - apply Nat.eqb_eq in X0. apply expr_eqb_eq in X. subst w' v'. destruct HX as (H1 & H2 & H3).
    pose proof (SAD b o b' o' _ _ Heq H2 Hfl) as ES.
    split; [exact H1|]. split; [unfold flat in *; rewrite ES; exact H2|]. rewrite (AD _ _ ES). exact H3.
  - apply expr_eqb_eq in X. subst n'. destruct HX as [H1 H2].
    pose proof (SAD b o b' o' _ _ Heq H1 Hfl) as ES. split; [unfold flat in *; rewrite ES; exact H1|]. rewrite ES. exact H2.
  - apply Nat.eqb_eq in X. apply expr_eqb_eq in X0. subst n' kk'. destruct HX as (H1 & H2 & H3).
    pose proof (SAD b o b' o' _ _ Heq H1 Hfl) as ES. split; [unfold flat in *; rewrite ES; exact H1|]. rewrite ES. split; [exact H2 | exact H3].
  - apply expr_eqb_eq in X. subst n'. destruct HX as [H1 H2].
    pose proof (SAD b o b' o' _ _ Heq H1 Hfl) as ES. split; [unfold flat in *; rewrite ES; exact H1|]. rewrite ES. exact H2.
  - apply Z.eqb_eq in X. apply expr_eqb_eq in X0. subst n' c'. destruct HX as [H1 H2].
    pose proof (SAD b o b' o' _ _ Heq H1 Hfl) as ES. split; [unfold flat in *; rewrite ES; exact H1|]. rewrite ES. exact H2.
  - apply expr_eqb_eq in X. subst n'. destruct HX as [H1 H2].
    pose proof (SAD b o b' o' _ _ Heq H1 Hfl) as ES. split; [unfold flat in *; rewrite ES; exact H1|]. rewrite ES. exact H2.
Qed.

Lemma seg_rom_off_hull : forall a : word, in_hull A (bv_unsigned a) = false -> seg_rom SEGS a = None.
Proof using SEGS_in_hull.
  intros a Ha. unfold seg_rom.
  rewrite (memory_read1_hidden SEGS (fun x => negb (in_hull A (bv_unsigned x)))); [reflexivity| |].
  - intros x Hx. apply SEGS_in_hull. apply negb_true_iff in Hx. exact Hx.
  - rewrite Ha. reflexivity.
Qed.

Lemma rdn_bytes_some : forall M (a : word) w bs,
  rdn SEGS M a w = Some bs ->
  forall x : word, (bv_unsigned a <= bv_unsigned x < bv_unsigned a + Z.of_nat w)%Z ->
  in_hull A (bv_unsigned x) = false -> M x <> None.
Proof using SEGS_in_hull.
  intros M a w. revert a. induction w as [|w IH]; intros a bs Hr x Hx Hh; [lia|].
  cbn [rdn] in Hr.
  destruct (Z.eq_dec (bv_unsigned x) (bv_unsigned a)) as [Heq|Hne].
  - assert (x = a) by (apply bv_eq; exact Heq). subst x.
    destruct (M a) eqn:HMa; [congruence|]. rewrite (seg_rom_off_hull a Hh) in Hr. discriminate.
  - destruct (match M a with Some b => Some b | None => seg_rom SEGS a end) as [b|]; [|discriminate].
    destruct (rdn SEGS M (a + 1)%bv w) as [rest|] eqn:Hr2; [|discriminate].
    pose proof (u64_range x).
    assert (Hu1 : bv_unsigned (a + 1)%bv = (bv_unsigned a + 1)%Z) by (apply u_add1; lia).
    eapply (IH (a + 1)%bv rest Hr2); [rewrite Hu1; lia | exact Hh].
Qed.

Lemma cover1_sound : forall E M k b i e,
  know_ok SEGS E M k -> cover1 k b i = Some e ->
  (i < e)%Z /\ forall j, (i <= j < e)%Z -> in_hull A (uE E b + j) = false ->
     (0 <= uE E b + j < 2 ^ 64)%Z /\ M (Z_to_bv 64 (uE E b + j)) <> None.
Proof using SEGS_in_hull.
  intros E M k b i e HK. induction k as [|K r IH]; intros H; [discriminate|].
  inversion HK as [|K' r' HKK Hr]; subst. cbn [cover1] in H.
  match type of H with (match ?h with Some e0 => Some e0 | None => _ end = _) => destruct h as [e1|] eqn:Hhit end;
    [injection H as <- | exact (IH Hr H)].
  clear IH Hr HK.
  assert (ZF : forall kb kk l (P : option byte -> Prop),
            (flat E (SA kb kk) (elenZ E (ELit l)) /\ forall i0, (0 <= i0 < elenZ E (ELit l))%Z -> P (M (Z_to_bv 64 (estart E (SA kb kk) + i0)))) ->
            (forall x, P x -> x <> None) ->
            (if (expr_eqb b kb && Z.leb 0 l && Z.ltb l two64 && Z.leb kk i && Z.ltb i (kk + l))%bool then Some (kk + l)%Z else None) = Some e1 ->
            (i < e1)%Z /\ forall j, (i <= j < e1)%Z -> in_hull A (uE E b + j) = false ->
               (0 <= uE E b + j < 2 ^ 64)%Z /\ M (Z_to_bv 64 (uE E b + j)) <> None).
  { intros kb kk l P [Hfl Hall] HP Hc.
    destruct (expr_eqb b kb && Z.leb 0 l && Z.ltb l two64 && Z.leb kk i && Z.ltb i (kk + l))%bool eqn:Hcnd; [|discriminate].
    injection Hc as <-.
    repeat match type of Hcnd with (_ && _)%bool = true => apply andb_prop in Hcnd as [Hcnd ?X] end.
    apply expr_eqb_eq in Hcnd. subst kb. apply Z.leb_le in X2. apply Z.ltb_lt in X1. apply Z.leb_le in X0. apply Z.ltb_lt in X.
    unfold two64 in X1. rewrite (elenZ_lit E l) in Hfl, Hall by lia.
    destruct Hfl as (F1 & F2 & F3 & F4). unfold estart in *; cbn [a_base a_off] in *. unfold uE.
    split; [lia|]. intros j Hj Hh. split; [lia|].
    replace (bv_unsigned (edenot E b) + j)%Z with (bv_unsigned (edenot E b) + kk + (j - kk))%Z by lia.
    apply HP. apply Hall. lia. }
  destruct K as [[kb kk] w v|[kb kk] [l| | | | | | |]|[kb kk] [l| | | | | | |] bk| | | | | |[kb kk] [l| | | | | | |] fc|[kb kk] [l| | | | | | |]];
    try discriminate.
  -
    destruct (expr_eqb b kb && Z.leb kk i && Z.ltb i (kk + Z.of_nat w))%bool eqn:Hcnd; [|discriminate]. injection Hhit as <-.
    apply andb_prop in Hcnd as [Hcnd X]. apply andb_prop in Hcnd as [Hb X0].
    apply expr_eqb_eq in Hb. subst kb. apply Z.leb_le in X0. apply Z.ltb_lt in X.
    cbn [kentry_ok] in HKK. destruct HKK as (Hw & Hfl & Hrd).
    pose proof (flat_u E _ _ Hfl) as Hu. destruct Hfl as (F1 & F2 & F3 & F4). unfold estart in *; cbn [a_base a_off] in *. unfold uE.
    split; [lia|]. intros j Hj Hh. split; [lia|].
    apply (rdn_bytes_some M _ w _ Hrd); rewrite ?Hu, ?u64_lit by lia; [lia | exact Hh].
  -   eapply (ZF kb kk l (fun x => x = Some (Z_to_bv 8 0))); [exact HKK | intros x ->; discriminate | exact Hhit].
  -   cbn [kentry_ok] in HKK. destruct HKK as (Hfl & Hlen & Hall).
    eapply (ZF kb kk l (fun x => exists b0, x = Some b0)); [split; [exact Hfl | intros i0 Hi0; eexists; apply Hall; exact Hi0] | intros x [b0 ->]; discriminate | exact Hhit].
  -   eapply (ZF kb kk l (fun x => x = Some (Z_to_bv 8 fc))); [exact HKK | intros x ->; discriminate | exact Hhit].
  -   eapply (ZF kb kk l (fun x => x <> None)); [exact HKK | intros x Hx; exact Hx | exact Hhit].
Qed.

Lemma cover_x_sound : forall fuel E M k b i stop,
  know_ok SEGS E M k -> cover_x fuel k b i stop = true ->
  forall j, (i <= j < stop)%Z -> in_hull A (uE E b + j) = false ->
    (0 <= uE E b + j < 2 ^ 64)%Z /\ M (Z_to_bv 64 (uE E b + j)) <> None.
Proof using SEGS_in_hull.
  induction fuel as [|f IH]; intros E M k b i stop HK H j Hj Hh; [discriminate|].
  cbn [cover_x] in H. destruct (Z.leb_spec stop i); [lia|].
  destruct (cover1 k b i) as [e|] eqn:Hc; [|discriminate].
  destruct (Z.ltb_spec i e); [|discriminate].
  destruct (cover1_sound E M k b i e HK Hc) as [_ Hcov].
  destruct (Z.lt_ge_cases j e).
  - apply Hcov; [lia | exact Hh].
  - eapply IH; [exact HK | exact H | lia | exact Hh].
Qed.

Lemma kunk_covered_sound : forall E M k K, know_ok SEGS E M k -> kunk_covered A k K = true -> kentry_ok SEGS E M K.
Proof using HULL_ok SEGS_in_hull.
  intros E M k K HK H. unfold kunk_covered in H.
  destruct K as [| | | | | | | | |[b o] [n| | | | | | |]]; try discriminate.
  repeat match type of H with (_ && _)%bool = true => apply andb_prop in H as [H ?X] end.
  apply Z.ltb_lt in H. apply Z.leb_le in X3. apply Z.leb_le in X2.
  pose proof (flat_x_sound E M k b o (ELit n) HK X1) as (F1 & F2 & F3).
  pose proof (ranges_apart_x_sound SEGS E M k _ _ _ _ _ _ HK X0) as AP0.
  cbn [edenot] in F2, F3. rewrite u64_lit in F2, F3 by lia.
  pose proof HULL_ok as HU; unfold hull_ok, KHI in HU.
  rewrite (elenZ_lit E n) in AP0 by lia. rewrite (elenZ_lit E (img_hi A - img_lo A)) in AP0 by lia.
  unfold estart in AP0; cbn [a_base a_off edenot] in AP0. rewrite u_lit0 in AP0.
  cbn [kentry_ok]. rewrite elenZ_lit by lia. split.
  - unfold flat, estart in *; cbn [a_base a_off] in *. lia.
  - intros i Hi. unfold estart in *; cbn [a_base a_off] in *.
    replace (bv_unsigned (edenot E b) + o + i)%Z with (uE E b + (o + i))%Z by (unfold uE; lia).
    apply (cover_x_sound _ E M k b o (o + n) HK X); [lia|].
    unfold in_hull, uE. apply andb_false_iff.
    destruct AP0 as [AP0|AP0]; [left; apply Z.leb_gt; lia | right; apply Z.ltb_ge; lia].
Qed.

Lemma kn_incl_h_sound : forall E M k tk, know_ok SEGS E M k -> kn_incl_h A k tk = true -> know_ok SEGS E M tk.
Proof using HULL_ok SEGS_in_hull.
  intros E M k tk HK H. unfold kn_incl_h in H. apply Forall_forall. intros K Hin.
  pose proof (proj1 (forallb_forall _ _) H K Hin) as HK1. unfold kn_incl1_h in HK1.
  destruct (existsb (fun X => kentry_eqb X K) k) eqn:Hex1.
  { apply existsb_exists in Hex1 as [X [HinX Heq]]. apply kentry_eqb_eq in Heq. subst. exact (proj1 (Forall_forall _ _) HK K HinX). }

  assert (IMG : kimg_sub_covered k K = true -> kentry_ok SEGS E M K).
  { intros Hc. unfold kimg_sub_covered in Hc. destruct K as [| | |lo hi| | | | | |]; try discriminate.
    apply existsb_exists in Hc as [X [HinX HX]]. destruct X as [| | |lo' hi'| | | | | |]; try discriminate.
    apply andb_prop in HX as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
    pose proof (proj1 (Forall_forall _ _) HK _ HinX) as HKX. cbn [kentry_ok] in HKX |- *.
    destruct HKX as (Ha & Hb & Hc). split; [lia|]. split; [lia|]. intros i Hi. apply Hc. lia. }
  destruct (kflat_h k K) eqn:Hfl.
  - destruct (existsb (fun X => kentry_eqb_h X K) k) eqn:Hex.
    + apply existsb_exists in Hex as [X [HinX Heq]].
      eapply kentry_eqb_h_sound; [exact HK | exact (proj1 (Forall_forall _ _) HK X HinX) | exact Heq | exact Hfl].
    + destruct (kimg_sub_covered k K) eqn:Himg; [exact (IMG eq_refl)|]. eapply kunk_covered_sound; [exact HK | exact HK1].
  - destruct (kimg_sub_covered k K) eqn:Himg; [exact (IMG eq_refl)|]. eapply kunk_covered_sound; [exact HK | exact HK1].
Qed.

Definition is_havoc (lo hi : nat) (t : expr) : option nat :=
  match t with EVar v => if (Nat.leb lo v && Nat.ltb v hi)%bool then Some v else None | _ => None end.

Fixpoint henv (lo hi : nat) (E : env) (rs ts : list expr) : env :=
  match rs, ts with
  | r :: rs', t :: ts' =>
      let E1 := henv lo hi E rs' ts' in
      match is_havoc lo hi t with Some v => upd E1 v (edenot E r) | None => E1 end
  | _, _ => E
  end.

Lemma is_havoc_range : forall lo hi t v, is_havoc lo hi t = Some v -> t = EVar v /\ (lo <= v < hi)%nat.
Proof using .
  intros lo hi t v H. destruct t; try discriminate. cbn [is_havoc] in H.
  destruct (Nat.leb lo n && Nat.ltb n hi)%bool eqn:Hc; [|discriminate]. injection H as <-.
  apply andb_prop in Hc as [H1 H2]. apply Nat.leb_le in H1. apply Nat.ltb_lt in H2. split; [reflexivity | lia].
Qed.

Lemma henv_agree : forall lo hi E rs ts, env_agree lo E (henv lo hi E rs ts).
Proof using .
  intros lo hi E rs. induction rs as [|r rs IH]; intros [|t ts]; cbn [henv]; try apply env_agree_refl.
  destruct (is_havoc lo hi t) as [v|] eqn:Hv; [|apply IH].
  apply is_havoc_range in Hv as [_ Hv]. eapply env_agree_trans; [apply IH|]. eapply env_agree_le; [apply upd_agree | lia].
Qed.

Lemma henv_high : forall lo hi E rs ts n, (hi <= n)%nat -> ev (henv lo hi E rs ts) n = ev E n.
Proof using .
  intros lo hi E rs. induction rs as [|r rs IH]; intros [|t ts] n Hn; cbn [henv]; try reflexivity.
  destruct (is_havoc lo hi t) as [v|] eqn:Hv; [|apply IH; exact Hn].
  apply is_havoc_range in Hv as [_ Hv]. cbn [upd ev]. destruct (Nat.eqb_spec n v); [lia|]. apply IH. exact Hn.
Qed.

Lemma regs_match_h_char : forall lo hi seen rs ts, regs_match_h lo hi seen rs ts = true ->
  length rs = length ts /\
  forall i, (i < length ts)%nat ->
    (exists v, is_havoc lo hi (nth i ts (ELit 0)) = Some v /\ ~ In v seen /\
               forall i', (i' < i)%nat -> is_havoc lo hi (nth i' ts (ELit 0)) <> Some v)
    \/ (is_havoc lo hi (nth i ts (ELit 0)) = None /\ nth i ts (ELit 0) = nth i rs (ELit 0) /\ AP.expr_vars_lt lo (nth i ts (ELit 0)) = true).
Proof using .
  intros lo hi seen rs. revert seen. induction rs as [|r rs IH]; intros seen [|t ts] H; cbn [regs_match_h length] in H |- *; try discriminate.
  - split; [reflexivity | intros i Hi; lia].
  - assert (STEP : forall seen', regs_match_h lo hi seen' rs ts = true -> (forall v, In v seen -> In v seen') ->
              (forall v, is_havoc lo hi t = Some v -> In v seen') ->
              length rs = length ts /\ forall i, (Datatypes.S i < Datatypes.S (length ts))%nat ->
                (exists v, is_havoc lo hi (nth (Datatypes.S i) (t :: ts) (ELit 0)) = Some v /\ ~ In v seen /\
                   forall i', (i' < Datatypes.S i)%nat -> is_havoc lo hi (nth i' (t :: ts) (ELit 0)) <> Some v)
                \/ (is_havoc lo hi (nth (Datatypes.S i) (t :: ts) (ELit 0)) = None /\ nth (Datatypes.S i) (t :: ts) (ELit 0) = nth (Datatypes.S i) (r :: rs) (ELit 0)
                    /\ AP.expr_vars_lt lo (nth (Datatypes.S i) (t :: ts) (ELit 0)) = true)).
    { intros seen' Hm Hsub Ht. destruct (IH seen' ts Hm) as [Hlen Hc]. split; [exact Hlen|].
      intros i Hi. cbn [nth]. destruct (Hc i ltac:(lia)) as [[v (Hv & Hns & Hbefore)]|Hn]; [left|right; exact Hn].
      exists v. split; [exact Hv|]. split; [intros Hin; apply Hns; apply Hsub; exact Hin|].
      intros [|i'] Hi'; cbn [nth].
      - intros Heq. apply Hns. apply Ht. exact Heq.
      - apply Hbefore. lia. }
    destruct (is_havoc lo hi t) as [v|] eqn:Hv.
    + destruct t as [|w| | | | | |]; try discriminate. cbn [is_havoc] in Hv.
      destruct (Nat.leb lo w && Nat.ltb w hi)%bool eqn:Hr; [|discriminate]. injection Hv as Hwv. subst v.
      apply andb_prop in H as [Hnew Hm]. apply negb_true_iff in Hnew.
      assert (Hns : ~ In w seen).
      { intros Hin. enough (existsb (Nat.eqb w) seen = true) by congruence. apply existsb_exists. exists w. split; [exact Hin | apply Nat.eqb_refl]. }
      destruct (STEP (w :: seen) Hm ltac:(intros; right; assumption) ltac:(intros v' Hv'; injection Hv' as <-; left; reflexivity)) as [Hlen Hc].
      split; [rewrite Hlen; reflexivity|]. intros [|i] Hi; [|exact (Hc i Hi)].
      left. exists w. cbn [nth is_havoc]. rewrite Hr. split; [reflexivity|]. split; [exact Hns|]. intros i' Hi'. lia.
    + assert (Hm : (expr_eqb r t && AP.expr_vars_lt lo t && regs_match_h lo hi seen rs ts)%bool = true).
      { destruct t; try exact H. cbn [is_havoc] in Hv. destruct (Nat.leb lo n && Nat.ltb n hi)%bool; [discriminate | exact H]. }
      apply andb_prop in Hm as [Hm1 Hm]. apply andb_prop in Hm1 as [He Hvl]. apply expr_eqb_eq in He. subst t.
      destruct (STEP seen Hm ltac:(intros; assumption) ltac:(intros v' Hv'; discriminate Hv')) as [Hlen Hc].
      split; [rewrite Hlen; reflexivity|]. intros [|i] Hi; [|exact (Hc i Hi)].
      right. cbn [nth]. split; [exact Hv|]. split; [reflexivity | exact Hvl].
Qed.

Lemma henv_havoc : forall lo hi E rs ts i v,
  length rs = length ts -> (i < length ts)%nat ->
  is_havoc lo hi (nth i ts (ELit 0)) = Some v ->
  (forall i', (i' < i)%nat -> is_havoc lo hi (nth i' ts (ELit 0)) <> Some v) ->
  ev (henv lo hi E rs ts) v = edenot E (nth i rs (ELit 0)).
Proof using .
  intros lo hi E rs. induction rs as [|r rs IH]; intros [|t ts] i v Hlen Hi Hv Hbefore; cbn [length] in *; try lia.
  cbn [henv]. destruct i as [|i]; cbn [nth] in *.
  - rewrite Hv. apply upd_at.
  - destruct (is_havoc lo hi t) as [v'|] eqn:Ht.
    + cbn [upd ev]. destruct (Nat.eqb_spec v v').
      * subst v'. exfalso. exact (Hbefore 0%nat ltac:(lia) Ht).
      * apply IH; [lia | lia | exact Hv |]. intros i' Hi'. exact (Hbefore (Datatypes.S i') ltac:(lia)).
    + apply IH; [lia | lia | exact Hv |]. intros i' Hi'. exact (Hbefore (Datatypes.S i') ltac:(lia)).
Qed.

Lemma regs_match_h_sound : forall lo hi E rs ts R,
  regs_match_h lo hi [] rs ts = true -> length ts = 32%nat -> regs_ok E rs R -> regs_ok (henv lo hi E rs ts) ts R.
Proof using .
  intros lo hi E rs ts R H Hlen HR. destruct (regs_match_h_char lo hi [] rs ts H) as [Hl Hc].
  intros r. unfold sr_get. destruct (bv_eqb r 0) eqn:Hr0; [exact (eq_trans (HR r) ltac:(unfold sr_get; rewrite Hr0; reflexivity))|].
  pose proof (ridx_range r) as Hlt. specialize (HR r). unfold sr_get in HR. rewrite Hr0 in HR. rewrite HR.
  destruct (Hc (ridx r) ltac:(lia)) as [[v (Hv & _ & Hbefore)]|(Hn & Heq & Hvl)].
  - destruct (is_havoc_range _ _ _ _ Hv) as [Et _]. rewrite Et. cbn [edenot]. symmetry. apply (henv_havoc lo hi E rs ts (ridx r) v Hl ltac:(lia) Hv Hbefore).
  - rewrite Heq in Hvl |- *. eapply (edenot_agree' lo); [apply henv_agree | exact Hvl].
Qed.

Lemma cs_ok_reenv : forall b E E' cs sr' R FULL model,
  cs_ok E cs R FULL model -> env_agree b E E' -> (nx0 <= b)%nat ->
  AP.kn_vars_lt b (kn cs) = true -> maps_vars_lt b (a_maps cs) = true -> pairs_vars_lt b (a_vis cs ++ a_ghost cs) = true ->
  AP.expr_vars_lt b (a_brk cs) = true -> fd_vars_lt b (a_fd cs) = true ->
  regs_ok E' sr' R ->
  cs_ok E' (set_regs cs sr') R FULL model.
Proof using SINV_agree argH_agree.
  intros b E E' cs sr' R FULL model HC Hag Hb Hkn Hmaps Hallow Hbrk Hfd HR.
  pose proof (hid_agree b E E' cs model Hag Hb Hallow) as HH.
  rewrite <- (hid_ext E' cs (set_regs cs sr') model eq_refl) in HH.
  pose proof (allowA_agree b E E' cs Hag Hallow) as HA.
  assert (HA2 : allowA E' (set_regs cs sr') = allowA E' cs) by reflexivity. rewrite <- HA2 in HA. clear HA2.
  destruct HC; constructor; cbn [set_regs with_ss a_ss mk_ss s_regs s_log s_know kn a_maps a_totsz a_ylo a_eager a_vis a_ghost a_abytes a_brk a_fd a_tidset] in *;
    rewrite ?HA; try assumption; try reflexivity.
  - unfold Mr in *. rewrite HH. eapply know_ok_agree'; eassumption.
  - eapply fds_ok_agree; eassumption.
  - eapply maps_match_agree; [exact Hag | exact Hmaps | assumption].
  - eapply holes_agree; [exact Hag | exact Hmaps | assumption].
  - apply Forall_forall. intros m Hin Hk.
    pose proof (proj1 (forallb_forall _ _) Hmaps m Hin) as Hm. apply andb_prop in Hm as [H1 H2].
    unfold amap_den. rewrite <- (edenot_agree' b E E' _ Hag H1), <- (edenot_agree' b E E' _ Hag H2).
    exact (proj1 (Forall_forall _ _) co_none0 m Hin Hk).
  - apply Forall_forall. intros m Hin Hk a Ha.
    pose proof (proj1 (forallb_forall _ _) Hmaps m Hin) as Hm. apply andb_prop in Hm as [H1 H2].
    rewrite <- (edenot_agree' b E E' _ Hag H1), <- (edenot_agree' b E E' _ Hag H2) in Ha.
    exact (proj1 (Forall_forall _ _) co_kinds0 m Hin Hk a Ha).
  - rewrite <- (edenot_agree' b E E' _ Hag Hbrk). assumption.
  - intros a. rewrite HH. change (in_ghost E' (set_regs cs sr')) with (in_ghost E' cs). rewrite (in_ghost_agree b E E' cs Hag Hallow). exact (co_zero0 a).
  - eapply SINV_agree; [eapply env_agree_le; [exact Hag | exact Hb] | assumption].
  - intros E2 Hag2. apply co_isp0. eapply env_agree_trans; [eapply env_agree_le; [exact Hag | exact Hb] | exact Hag2].
  - intros a Ha. apply co_argh0. rewrite (argH_agree E E' a) by (eapply env_agree_le; [exact Hag | exact Hb]). exact Ha.
Qed.

Lemma entails_h_sound : forall lo hi E cs T R FULL model,
  cs_ok E cs R FULL model -> entails_h A lo hi cs T = true -> (nx0 <= lo)%nat -> length (s_regs (a_ss T)) = 32%nat ->
  exists E', env_agree lo E E' /\ (forall n, (hi <= n)%nat -> ev E' n = ev E n) /\ cs_ok E' T R FULL model /\ pc T = pc cs.
Proof using HULL_ok SEGS_in_hull SINV_agree argH_agree.
  intros lo hi E cs T R FULL model HC H Hlo Hlen. unfold entails_h in H.
  repeat match type of H with (_ && _)%bool = true => apply andb_prop in H as [H ?X] end.
  rename H into Hpc. apply Z.eqb_eq in Hpc.
  match goal with Hl : match s_log (a_ss T) with _ => _ end = true |- _ => rename Hl into HL; destruct (s_log (a_ss T)) eqn:HL'; [clear HL; rename HL' into HL|discriminate] end.
  match goal with Hl : match s_resv (a_ss T) with _ => _ end = true |- _ => rename Hl into HRV; destruct (s_resv (a_ss T)) eqn:HRV'; [discriminate|clear HRV; rename HRV' into HRV] end.
  match goal with Hr : regs_match_h _ _ _ _ _ = true |- _ => rename Hr into Hregs end.
  match goal with Hm : list_eqb amap_eqb _ _ = true |- _ => apply (list_eqb_eq amap_eqb amap_eqb_eq) in Hm; rename Hm into Hmaps end.
  match goal with Ha : list_eqb pair_eqb (a_vis cs) _ = true |- _ => apply (list_eqb_eq pair_eqb pair_eqb_eq) in Ha; rename Ha into Hallow end.
  match goal with Hg : list_eqb pair_eqb (a_ghost cs) _ = true |- _ => apply (list_eqb_eq pair_eqb pair_eqb_eq) in Hg; rename Hg into Hghost end.
  match goal with Hb : expr_eqb (a_brk cs) _ = true |- _ => apply expr_eqb_eq in Hb; rename Hb into Hbrk end.
  match goal with Hf : afd_eqb _ _ = true |- _ => apply afd_eqb_eq in Hf; rename Hf into Hfd end.
  match goal with Ht : Bool.eqb _ _ = true |- _ => apply eqb_prop in Ht; rename Ht into Htid end.
  match goal with Hk : kn_incl_h _ _ (kn T) = true |- _ => rename Hk into Hkn end.
  repeat match goal with Hz : Z.leb _ _ = true |- _ => apply Z.leb_le in Hz end.
  set (E' := henv lo hi E (s_regs (a_ss cs)) (s_regs (a_ss T))).
  exists E'. split; [apply henv_agree|]. split; [intros; apply henv_high; assumption|]. split; [|symmetry; exact Hpc].

  set (Tc := set_regs T (s_regs (a_ss cs))).
  assert (Evis : a_vis Tc = a_vis cs) by (unfold Tc; cbn [set_regs with_ss a_vis]; symmetry; exact Hallow).
  assert (HA : allowA E Tc = allowA E cs) by (unfold allowA; unfold Tc; cbn [set_regs with_ss a_vis a_ghost]; rewrite Hallow, Hghost; reflexivity).
  assert (HH : hid E Tc model = hid E cs model) by (apply hid_ext; exact Evis).
  assert (HC1 : cs_ok E Tc R FULL model).
  { destruct HC; constructor; rewrite ?HA;
      try (unfold Tc; cbn [set_regs with_ss a_ss mk_ss s_regs s_log s_know kn a_maps a_totsz a_ylo a_eager a_vis a_ghost a_abytes a_brk a_fd a_tidset];
           rewrite <- ?Hmaps, <- ?Hallow, <- ?Hghost, <- ?Hbrk, <- ?Hfd, <- ?Htid; first [assumption | reflexivity | lia
                                                                                         | (eapply co_res_ylo_mono; [|eassumption]; lia)]).
    - unfold Mr. rewrite HH. eapply kn_incl_h_sound; [exact co_know0 | exact Hkn].
    - unfold Tc. cbn [set_regs with_ss a_maps a_ylo]. rewrite <- Hmaps. eapply holes_mono; [exact co_holes0 | lia].
    - destruct co_split0 as [Y HY]. exists Y. split; [unfold Tc; cbn [set_regs with_ss a_ylo]; lia | apply HY].
    - intros a. rewrite HH. replace (in_ghost E Tc) with (in_ghost E cs) by (unfold in_ghost, Tc; cbn [set_regs with_ss a_ghost]; rewrite Hghost; reflexivity).
      exact (co_zero0 a). }

  assert (ET : T = set_regs Tc (s_regs (a_ss T))).
  { subst Tc. clear - HL HRV. destruct T as [[p sr lg k nx rv] m t y e v g ab br f ti]. cbn in HL, HRV. subst lg rv. reflexivity. }
  rewrite ET at 1. eapply (cs_ok_reenv lo); try eassumption.
  - apply henv_agree.
  - unfold pairs_vars_lt, Tc. cbn [set_regs with_ss a_vis a_ghost]. rewrite forallb_app. apply andb_true_intro; split; assumption.
  - apply regs_match_h_sound; [exact Hregs | exact Hlen | exact (co_regs _ _ _ _ _ HC)].
Qed.

Lemma diamond_join_sound : forall nx joinpc rs ca cb csj,
  node_diamond_join A nx0 nx joinpc rs ca cb = Some csj ->
  (forall E R FULL model, cs_ok E ca R FULL model ->
     exists E', (env_agree nx0 E E' /\ env_agree nx E E') /\ cs_ok E' csj R FULL model /\ pc csj = pc ca)
  /\ (forall E R FULL model, cs_ok E cb R FULL model ->
     exists E', (env_agree nx0 E E' /\ env_agree nx E E') /\ cs_ok E' csj R FULL model /\ pc csj = pc cb).
Proof using HULL_ok SEGS_in_hull SINV_agree argH_agree.
  intros nx joinpc rs ca cb csj H. unfold node_diamond_join in H.
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
  injection H as <-.
  repeat match type of Hc with (_ && _)%bool = true => apply andb_prop in Hc as [Hc ?X] end.
  match goal with Hl : Nat.eqb (length ?l) 32 = true |- _ => apply Nat.eqb_eq in Hl; rename Hl into Hlen end.
  match goal with Hl : Nat.leb nx0 ?v = true |- _ => apply Nat.leb_le in Hl; rename Hl into Hn0 end.
  split; intros E R FULL model HC.
  - match goal with Hea : entails_h A ?lo ?hi ca ?T = true |- _ =>
      destruct (entails_h_sound lo hi E ca T R FULL model HC Hea Hn0 Hlen) as (E' & Hag & _ & HC' & Hpc) end.
    exists E'. split; [split; eapply env_agree_le; [exact Hag | lia | exact Hag | lia] | split; [exact HC' | exact Hpc]].
  - match goal with Hea : entails_h A ?lo ?hi cb ?T = true |- _ =>
      destruct (entails_h_sound lo hi E cb T R FULL model HC Hea Hn0 Hlen) as (E' & Hag & _ & HC' & Hpc) end.
    exists E'. split; [split; eapply env_agree_le; [exact Hag | lia | exact Hag | lia] | split; [exact HC' | exact Hpc]].
Qed.

Lemma loop_ok_facts : forall cs J N inv nhi,
  loop_ok nx0 cs J N inv = Some nhi ->
  fresh_ok nx0 cs = true /\ (nxt cs <= J)%nat /\ (J < nxt inv)%nat /\ s_log (a_ss inv) = [] /\
  length (s_regs (a_ss inv)) = 32%nat /\ AP.expr_vars_lt (nxt cs) N = true /\
  xhi (kn cs) N = Some nhi /\ nhi < two64.
Proof using .
  intros cs J N inv nhi H. unfold loop_ok in H.
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
  destruct (xhi (kn cs) N) as [h|] eqn:Hx; [|discriminate]. destruct (Z.ltb h two64) eqn:Hlt; [|discriminate]. injection H as <-.
  apply Z.ltb_lt in Hlt.
  repeat match type of Hc with (_ && _)%bool = true => apply andb_prop in Hc as [Hc ?X] end.
  apply Nat.leb_le in X12. apply Nat.ltb_lt in X11.
  destruct (s_log (a_ss inv)); [|discriminate]. apply Nat.eqb_eq in X7.
  repeat split; try assumption; reflexivity.
Qed.

Lemma pc_inst : forall inv J e, pc (inst inv J e) = pc inv.
Proof using . reflexivity. Qed.

Lemma check_vars : forall bfuel fuel lc p cs s,
  CHECK bfuel fuel lc cs p = COk s -> shape_vars_lt nx0 s = true.
Proof using .
  intros bfuel fuel. induction fuel as [|fuel IH]; intros lc p cs s Hc; [discriminate|].
  cbn [AP.check] in Hc.
  match type of Hc with (if ?g then _ else _) = _ => destruct g; [discriminate|] end.
  destruct p as [stops k|e mid k1 k2|ce cmid ck1 ck2|db1 db2 dk1 dk2|sb1 sn1 sb2 sn2 k| |K k|jb joff jn k|ixs k|db dn k|gws k|bm k|hrs k|hbK k|r logc fb k|y k|ma mb|ia ib ic|qa qb|ka kb|x args k|xid xargs k|eid eargs k|bid bargs kb1 kb2|lJ lN linv lbody lk| |h| | |fi fsz fk|gi gsz gk|gb gn gk2|ub un uk|hlo hhi hk|ilo ihi ik|djp drs dk|rnm rnk|cpk|vj vjs vlo vka vk|mj|ab an ak|hws hwk|rsr rse rsk|iha ihb ihc|hcb hcn hck|bka bkb|cjb1 cjb2 cjp cjrs cjk|far fak|vsb vsn vsk|kjb1 kjo1 kjn1 kjb2 kjo2 kjn2 kjk|iww iwfs iwk].
  - destruct (run_block_gc SEGS IT _ KC bfuel (stops ++ STOPS A) cs) as [cs1|]; [|discriminate]. exact (IH _ k cs1 s Hc).
  - destruct (AP.expr_vars_lt nx0 e) eqn:Hv; [|discriminate].
    destruct (crange (kn cs) e) as [[lo hi]|]; [|discriminate].
    destruct (Z.leb lo mid && Z.ltb mid hi)%bool.
    2: { destruct (Z.leb hi mid); [exact (IH _ k1 _ s Hc) | exact (IH _ k2 _ s Hc)]. }
    destruct (CHECK bfuel fuel lc (set_kn cs (KRange e lo mid :: kn cs)) k1) as [s1|] eqn:H1; [|discriminate].
    destruct (CHECK bfuel fuel lc (set_kn cs (KRange e (mid+1) hi :: kn cs)) k2) as [s2|] eqn:H2; [|discriminate].
    injection Hc as <-. cbn [shape_vars_lt]. rewrite Hv, (IH _ k1 _ s1 H1), (IH _ k2 _ s2 H2). reflexivity.
  - destruct (crange (kn cs) ce) as [[lo hi]|]; [|discriminate].
    destruct (Z.leb lo cmid && Z.ltb cmid hi)%bool.
    2: { cbn [negb] in Hc. destruct (Z.leb hi cmid); [exact (IH _ ck1 _ s Hc) | exact (IH _ ck2 _ s Hc)]. }
    cbn [negb] in Hc. cbv zeta in Hc.
    destruct (kn_contra (kn (set_kn cs (KRange ce lo cmid :: kn cs)))); [exact (IH _ ck2 _ s Hc)|].
    destruct (kn_contra (kn (set_kn cs (KRange ce (cmid + 1) hi :: kn cs)))); [exact (IH _ ck1 _ s Hc)|].
    destruct (CHECK bfuel fuel lc (set_kn cs (KRange ce lo cmid :: kn cs)) ck1) as [s1|] eqn:H1; [|discriminate].
    destruct (CHECK bfuel fuel lc (set_kn cs (KRange ce (cmid+1) hi :: kn cs)) ck2) as [s2|] eqn:H2; [|discriminate].
    destruct (shape_eqb s1 s2); [|discriminate]. injection Hc as <-. exact (IH _ ck1 _ s1 H1).
  - destruct (node_casedisj cs db1 db2) as [[csa csb]|]; [|discriminate].
    destruct (CHECK bfuel fuel lc csa dk1) as [s1|] eqn:H1; [|discriminate].
    destruct (CHECK bfuel fuel lc csb dk2) as [s2|] eqn:H2; [|discriminate].
    destruct (shape_eqb s1 s2); [|discriminate]. injection Hc as <-. exact (IH _ dk1 _ s1 H1).
  - destruct (node_shdisj A cs sb1 sn1 sb2 sn2) as [cs1|]; [|discriminate]. exact (IH _ k cs1 s Hc).
  - destruct (kn_contra (kn cs)); [|discriminate]. injection Hc as <-. reflexivity.
  - destruct (fact_ok (kn cs) K); [|discriminate]. exact (IH _ k _ s Hc).
  - destruct (node_join SEGS cs jb joff jn) as [cs1|]; [|discriminate]. exact (IH _ k cs1 s Hc).
  - exact (IH _ k _ s Hc).
  - exact (IH _ k _ s Hc).
  - exact (IH _ k _ s Hc).
  - destruct (node_bump cs bm) as [cs1|]; [|discriminate]. exact (IH _ k cs1 s Hc).
  - destruct (node_havoc nx0 cs hrs) as [cs1|]; [|discriminate]. exact (IH _ k cs1 s Hc).
  - destruct (node_havocbig nx0 cs hbK) as [cs1|]; [|discriminate]. exact (IH _ k cs1 s Hc).
  - destruct (node_fresh nx0 cs r logc fb) as [cs1|]; [|discriminate]. exact (IH _ k cs1 s Hc).
  - destruct (is_ecall_at SEGS cs); [|discriminate]. destruct (node_sys A nx0 y cs) as [cs1|]; [|discriminate]. exact (IH _ k cs1 s Hc).
  - destruct (is_ecall_at SEGS cs); [|discriminate]. destruct (node_mmap2 A nx0 LIMIT cs) as [[csa csb]|]; [|discriminate].
    exact (IH _ mb _ s Hc).
  - destruct (is_ecall_at SEGS cs); [|discriminate]. destruct (node_mmapin A LIMIT false cs) as [[[csa csb] cscs]|]; [|discriminate].
    exact (IH _ ib _ s Hc).
  - destruct (is_ecall_at SEGS cs); [|discriminate]. destruct (node_mprotect2 A LIMIT cs) as [[csa csb]|]; [|discriminate].
    exact (IH _ qb _ s Hc).
  - destruct (is_ecall_at SEGS cs); [|discriminate]. destruct (node_brk2 A LIMIT cs) as [[csa csb]|]; [|discriminate].
    destruct (CHECK bfuel fuel lc csa ka) as [sa|] eqn:H1; [|discriminate].
    destruct (CHECK bfuel fuel lc csb kb) as [sb|] eqn:H2; [|discriminate].
    destruct (shape_eqb sa sb); [|discriminate]. injection Hc as <-. exact (IH _ ka _ sa H1).
  - destruct (node_x SEGS A nx0 rz x args cs) as [cs1|]; [|discriminate]. exact (IH _ k cs1 s Hc).
  - destruct (XN xid xargs cs) as [cs1|]; [|discriminate]. exact (IH _ k cs1 s Hc).
  - destruct (XE eid eargs cs) as [[[fd ps] cs1]|]; [|discriminate].
    destruct (CHECK bfuel fuel lc cs1 k) as [s1|] eqn:H1; [|discriminate].
    injection Hc as <-. cbn [shape_vars_lt]. exact (IH _ k cs1 s1 H1).
  - destruct (XB bid bargs cs) as [[csa csb]|]; [|discriminate].
    destruct (CHECK bfuel fuel lc csa kb1) as [sa|] eqn:H1; [|discriminate].
    destruct (CHECK bfuel fuel lc csb kb2) as [sb|] eqn:H2; [|discriminate].
    injection Hc as <-. cbn [shape_vars_lt]. rewrite (IH _ kb1 _ sa H1), (IH _ kb2 _ sb H2). reflexivity.
  - destruct (loop_ok nx0 cs lJ lN linv) as [nhi|]; [|discriminate].
    destruct (Z.eqb (pc linv) (pc cs) && entails_h A (Datatypes.S lJ) (nxt linv) cs (inst linv lJ (ELit 0)))%bool; [|discriminate].
    destruct (CHECK bfuel fuel (Some (LC (pc cs) (inst linv lJ (eaddz (EVar lJ) 1)) (Datatypes.S lJ) (nxt linv))) (loop_body_state lJ lN nhi linv) lbody) as [sb|]; [|discriminate].
    destruct sb; try discriminate. exact (IH _ lk _ s Hc).
  - destruct lc as [[h nx lo hi|j' js' sk' b' lo']|]; [|discriminate|discriminate].
    destruct (Z.eqb (pc cs) h && entails_h A lo hi cs nx)%bool; [|discriminate]. injection Hc as <-. reflexivity.
  - destruct (HS h) as [ch|]; [|discriminate]. destruct (entails cs ch); [|discriminate]. injection Hc as <-. reflexivity.
  - destruct (is_ecall_at SEGS cs); [|discriminate]. destruct (node_exit cs); [|discriminate]. injection Hc as <-. reflexivity.
  - discriminate.
  - destruct (node_fog cs fi fsz) as [cs1|]; [|discriminate]. exact (IH _ fk cs1 s Hc).
  - destruct (node_fognew cs gi gsz) as [cs1|]; [|discriminate]. exact (IH _ gk cs1 s Hc).
  - destruct (node_ghost LIMIT cs gb gn) as [cs1|]; [|discriminate]. exact (IH _ gk2 cs1 s Hc).
  - destruct (node_unvis A cs ub un) as [cs1|]; [|discriminate]. exact (IH _ uk cs1 s Hc).
  - destruct (node_havocbrk nx0 cs hlo hhi) as [cs1|]; [|discriminate]. exact (IH _ hk cs1 s Hc).
  - destruct (node_intro nx0 cs ilo ihi) as [cs1|]; [|discriminate]. exact (IH _ ik cs1 s Hc).
  - destruct (branch_probe IT cs) as [e|]; [|discriminate].
    destruct (crange (kn cs) e) as [[lo hi]|]; [|discriminate].
    destruct (Z.ltb hi 1 || Z.ltb 0 lo)%bool.
    { destruct (run_block_gc SEGS IT _ KC bfuel (djp :: STOPS A) cs) as [cs1|]; [|discriminate].
      destruct (Z.eqb (pc cs1) djp); [|discriminate]. exact (IH _ dk cs1 s Hc). }
    cbv zeta in Hc.
    destruct (run_block_gc SEGS IT _ KC bfuel (djp :: STOPS A) (set_kn cs (KRange e lo 0 :: kn cs))) as [ca|]; [|discriminate].
    destruct (run_block_gc SEGS IT _ KC bfuel (djp :: STOPS A) (set_kn cs (KRange e 1 hi :: kn cs))) as [cb|]; [|discriminate].
    destruct (node_diamond_join A nx0 (nxt cs) djp drs ca cb) as [csj|]; [|discriminate]. exact (IH _ dk csj s Hc).
  - destruct (node_rename _ cs rnm) as [cs1|]; [|discriminate]. exact (IH _ rnk cs1 s Hc).
  - destruct (node_compact _ cs) as [cs1|]; [|discriminate]. exact (IH _ cpk cs1 s Hc).
  - destruct (via_ok nx0 cs vjs vlo); [|discriminate].
    destruct (CHECK bfuel fuel lc vjs vk) as [sk|]; [|discriminate]. exact (IH _ vka _ s Hc).
  - destruct lc as [[h nx lo hi|j' js' sk' b' lo']|]; [discriminate| |discriminate].
    destruct (Nat.eqb mj j' && Z.eqb (pc cs) (pc js') && shape_vars_lt nx0 sk' && entails_h A lo' (nxt js') cs js')%bool eqn:Ht; [|discriminate].
    injection Hc as <-. apply andb_prop in Ht as [Ht _]. apply andb_prop in Ht as [_ Hsv]. exact Hsv.
  - destruct (node_abstractcell A cs ab an) as [cs1|]; [|discriminate]. exact (IH _ ak cs1 s Hc).
  - destruct (node_havocwords nx0 cs hws) as [cs1|]; [|discriminate]. exact (IH _ hwk cs1 s Hc).
  - destruct (node_respell cs rsr rse) as [cs1|]; [|discriminate]. exact (IH _ rsk cs1 s Hc).
  -
    destruct (is_ecall_at SEGS cs); [|discriminate]. destruct (node_mmapin A LIMIT true cs) as [[[csa csb] cscs]|]; [|discriminate].
    exact (IH _ ihb _ s Hc).
  -
    destruct (node_havoccell SEGS nx0 cs hcb hcn) as [cs1|]; [|discriminate]. exact (IH _ hck cs1 s Hc).
  -
    destruct (is_ecall_at SEGS cs); [|discriminate]. destruct (node_brk2s A LIMIT cs) as [[csa csb]|]; [|discriminate].
    destruct (CHECK bfuel fuel lc csa bka) as [sa|] eqn:H1; [|discriminate].
    destruct (CHECK bfuel fuel lc csb bkb) as [sb|] eqn:H2; [|discriminate].
    destruct (shape_eqb sa sb); [|discriminate]. injection Hc as <-. exact (IH _ bka _ sa H1).
  -
    destruct (node_casedisj cs cjb1 cjb2) as [[csa csb]|]; [|discriminate].
    destruct (run_block_gc SEGS IT _ KC bfuel (cjp :: STOPS A) csa) as [ca|]; [|discriminate].
    destruct (run_block_gc SEGS IT _ KC bfuel (cjp :: STOPS A) csb) as [cb|]; [|discriminate].
    destruct (node_diamond_join A nx0 (nxt cs) cjp cjrs ca cb) as [csj|]; [|discriminate]. exact (IH _ cjk csj s Hc).
  -
    match type of Hc with context [AX2.deand ?x] => destruct (AX2.deand x) as [fe fsa] end. cbv beta iota in Hc.
    match type of Hc with context [node_fresh ?a1 ?a2 ?a3 ?a4 ?a5] => destruct (node_fresh a1 a2 a3 a4 a5) as [cs1|] end; [|discriminate].
    exact (IH _ fak cs1 s Hc).
  -
    destruct (vis_slice A LIMIT cs vsb vsn) as [cs1|]; [|discriminate]. exact (IH _ vsk cs1 s Hc).
  -
    destruct (node_kwrjoin cs kjb1 kjo1 kjn1 kjb2 kjo2 kjn2) as [cs1|]; [|discriminate]. exact (IH _ kjk cs1 s Hc).
  -
    destruct (node_introw nx0 cs iww iwfs) as [cs1|]; [|discriminate]. exact (IH _ iwk cs1 s Hc).
Qed.

Lemma list_set_nth_maps_match : forall E ms l i m sz,
  nth_error ms i = Some m -> is_fog m = false -> 0 <= sz < two64 ->
  bv_unsigned (edenot E (am_len m)) <= sz ->
  maps_match E ms l -> maps_match E (list_set_nth i (fog_token sz) ms) l.
Proof using .
  intros E ms. induction ms as [|m0 ms IH]; intros l i m sz Hn Hf Hsz Hle HM; [destruct i; discriminate|].
  destruct i as [|i]; cbn [nth_error] in Hn; cbn [list_set_nth maps_match] in *.
  - injection Hn as ->. rewrite Hf in HM. destruct HM as (l' & -> & HM).
    unfold fog_token, is_fog. cbn [am_kind am_len mkind_eqb]. right. exists (amap_den E m), l'.
    split; [reflexivity|]. split; [|exact HM]. unfold uE, amap_den. cbn [snd edenot]. rewrite u64_lit by (unfold two64 in Hsz; lia). exact Hle.
  - destruct (is_fog m0).
    + destruct HM as [HM|(iv & l' & -> & Hs & HM)]; [left; eapply IH; eassumption | right].
      exists iv, l'. split; [reflexivity|]. split; [exact Hs | eapply IH; eassumption].
    + destruct HM as (l' & -> & HM). exists l'. split; [reflexivity | eapply IH; eassumption].
Qed.

Lemma list_insert_nth_maps_match : forall E ms l i sz,
  maps_match E ms l -> maps_match E (list_insert_nth i (fog_token sz) ms) l.
Proof using .
  intros E ms. induction ms as [|m0 ms IH]; intros l i sz HM.
  - destruct i; cbn [list_insert_nth maps_match]; unfold fog_token, is_fog; cbn [am_kind mkind_eqb]; left; exact HM.
  - destruct i as [|i]; cbn [list_insert_nth].
    + cbn [maps_match]. unfold fog_token at 1. unfold is_fog at 1. cbn [am_kind mkind_eqb]. left. exact HM.
    + cbn [maps_match] in *. destruct (is_fog m0).
      * destruct HM as [HM|(iv & l' & -> & Hs & HM)]; [left; apply IH; exact HM | right].
        exists iv, l'. split; [reflexivity|]. split; [exact Hs | apply IH; exact HM].
      * destruct HM as (l' & -> & HM). exists l'. split; [reflexivity | apply IH; exact HM].
Qed.

Lemma In_list_set_nth : forall {T} (l : list T) i x y, In y (list_set_nth i x l) -> y = x \/ In y l.
Proof using .
  intros T l. induction l as [|a l IH]; intros i x y H; [destruct i; cbn in H; destruct H|].
  destruct i; cbn in H; destruct H as [H|H]; try (right; left; exact H); try (left; symmetry; exact H).
  - right. right. exact H.
  - destruct (IH _ _ _ H) as [->|H']; [left; reflexivity | right; right; exact H'].
Qed.
Lemma In_list_insert_nth : forall {T} (l : list T) i x y, In y (list_insert_nth i x l) -> y = x \/ In y l.
Proof using .
  intros T l. induction l as [|a l IH]; intros i x y H.
  - destruct i; cbn in H; destruct H as [H|[]]; left; symmetry; exact H.
  - destruct i; cbn in H; destruct H as [H|H]; try (left; symmetry; exact H); try (right; left; exact H).
    + right. exact H.
    + destruct (IH _ _ _ H) as [->|H']; [left; reflexivity | right; right; exact H'].
Qed.

Lemma cs_ok_with_maps : forall E cs R FULL model ms',
  cs_ok E cs R FULL model ->
  maps_match E ms' (vm_maps (m_vmmaps model)) ->
  (forall m, In m ms' -> m = fog_token (match am_len m with ELit z => z | _ => 0 end) \/ In m (a_maps cs)) ->
  cs_ok E (with_maps cs ms') R FULL model.
Proof using .
  intros E cs R FULL model ms' HC HM Hsub.
  assert (HMr : Mr E (with_maps cs ms') model FULL = Mr E cs model FULL) by reflexivity.
  assert (HA : allowA E (with_maps cs ms') = allowA E cs) by reflexivity.
  destruct HC; constructor; unfold with_maps; rewrite ?HMr, ?HA;
    cbn [a_ss a_maps a_totsz a_ylo a_eager a_vis a_ghost a_abytes a_brk a_fd a_tidset kn] in *; try assumption.
  -   apply Forall_forall. intros m Hin Hk. destruct (Hsub m Hin) as [Hm|Hm].
    + rewrite Hm in Hk. cbn in Hk. discriminate.
    + exact (proj1 (Forall_forall _ _) co_holes0 m Hm Hk).
  -   apply Forall_forall. intros m Hin Hk. destruct (Hsub m Hin) as [Hm|Hm].
    + rewrite Hm in Hk. cbn in Hk. destruct Hk; discriminate.
    + exact (proj1 (Forall_forall _ _) co_none0 m Hm Hk).
  -   apply Forall_forall. intros m Hin Hk. destruct (Hsub m Hin) as [Hm|Hm].
    + rewrite Hm in Hk. cbn in Hk. discriminate.
    + exact (proj1 (Forall_forall _ _) co_kinds0 m Hm Hk).
Qed.

Lemma fog_sound : forall E cs R FULL model i sz cs',
  cs_ok E cs R FULL model -> node_fog cs i sz = Some cs' -> cs_ok E cs' R FULL model /\ pc cs' = pc cs.
Proof using .
  intros E cs R FULL model i sz cs' HC H. unfold node_fog in H.
  destruct (nth_error (a_maps cs) i) as [m|] eqn:Hn; [|discriminate].
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
  injection H as <-. split; [|reflexivity].
  apply andb_prop in Hc as [Hc Hx]. apply andb_prop in Hc as [Hc Hs2]. apply andb_prop in Hc as [Hnf Hs1].
  apply negb_true_iff in Hnf. apply Z.leb_le in Hs1. apply Z.ltb_lt in Hs2.
  destruct (xhi (kn cs) (am_len m)) as [h|] eqn:Hh; [|discriminate]. apply Z.leb_le in Hx.
  pose proof (xhi_sound SEGS E _ (kn cs) (am_len m) h (co_know _ _ _ _ _ HC) Hh) as Hh'.
  apply cs_ok_with_maps; [exact HC | |].
  - eapply list_set_nth_maps_match; [exact Hn | exact Hnf | lia | lia | exact (co_maps _ _ _ _ _ HC)].
  - intros m' Hin. destruct (In_list_set_nth _ _ _ _ Hin) as [->|Hin']; [left; reflexivity | right; exact Hin'].
Qed.

Lemma fognew_sound : forall E cs R FULL model i sz cs',
  cs_ok E cs R FULL model -> node_fognew cs i sz = Some cs' -> cs_ok E cs' R FULL model /\ pc cs' = pc cs.
Proof using .
  intros E cs R FULL model i sz cs' HC H. unfold node_fognew in H.
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
  injection H as <-. split; [|reflexivity].
  apply cs_ok_with_maps; [exact HC | apply list_insert_nth_maps_match; exact (co_maps _ _ _ _ _ HC) |].
  intros m' Hin. destruct (In_list_insert_nth _ _ _ _ Hin) as [->|Hin']; [left; reflexivity | right; exact Hin'].
Qed.

Lemma page_allowedb_app_l : forall l1 l2 p, page_allowedb l1 p = true -> page_allowedb (l1 ++ l2) p = true.
Proof using . intros. unfold page_allowedb in *. rewrite existsb_app, H. reflexivity. Qed.
Lemma MInv_app_r : forall l1 l2 m, MInv l1 m -> eager_used m + A_bytes (l1 ++ l2) <= vm_limit (m_vmmaps m) -> MInv (l1 ++ l2) m.
Proof using .
  intros l1 l2 m [N1 N2 N3 N4 N5] Hb. constructor; try assumption.
  intros p Hp. apply page_allowedb_app_l. apply N3. exact Hp.
Qed.
Lemma allow1_cost : forall E b n nhi, bv_unsigned (edenot E n) <= nhi -> A_bytes (allow1 E (b, n)) <= vis_cost nhi.
Proof using HS KC SHADOW_ok XB XE XN.
  intros E b n nhi Hn. unfold allow1, vis_cost. cbn [A_bytes fst snd]. unfold sh_lo, sh_hi. cbn [fst snd].
  pose proof (u64_range (edenot E b)) as Rb. pose proof (u64_range (edenot E n)) as Rn. unfold uE in *. pose proof SHADOW_ok as So. unfold shadow_ok in So.
  pose proof (pageup_pagedown_gap (bv_unsigned (edenot E b)) (bv_unsigned (edenot E b) + bv_unsigned (edenot E n)) ltac:(lia)) as G1.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
  pose proof (pageup_pagedown_gap (shadow_off A + bv_unsigned (edenot E b) / 8)
                (shadow_off A + (bv_unsigned (edenot E b) + bv_unsigned (edenot E n)) / 8) ltac:(lia)) as G2.
  assert (G3 : (bv_unsigned (edenot E b) + bv_unsigned (edenot E n)) / 8 - bv_unsigned (edenot E b) / 8 <= nhi / 8 + 1) by lia.
  lia.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma ghost_sound : forall E cs R FULL model b n cs',
  cs_ok E cs R FULL model -> node_ghost LIMIT cs b n = Some cs' -> cs_ok E cs' R FULL model /\ pc cs' = pc cs.
Proof using HS KC SHADOW_ok XB XE XN.
  intros E cs R FULL model b n cs' HC H. unfold node_ghost in H.
  destruct (xhi (kn cs) n) as [nhi|] eqn:Hx; [|discriminate].
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
  injection H as <-. split; [|reflexivity].
  apply andb_prop in Hc as [Hc Hb]. apply Z.leb_le in Hb.
  pose proof (xhi_sound SEGS E _ (kn cs) n nhi (co_know _ _ _ _ _ HC) Hx) as Hn.
  set (cs' := ACS _ _ _ _ _ _ _ _ _ _ _).
  assert (HMr : Mr E cs' model FULL = Mr E cs model FULL) by reflexivity.
  assert (HA : allowA E cs' = allowA E cs ++ allow1 E (b, n)).
  { unfold allowA, cs'. cbn [a_vis a_ghost]. rewrite app_assoc, !flat_map_app. cbn [flat_map]. rewrite app_nil_r. reflexivity. }
  assert (HAB : A_bytes (allowA E cs') <= A_bytes (allowA E cs) + vis_cost nhi).
  { rewrite HA, A_bytes_app. pose proof (allow1_cost E b n nhi Hn). lia. }
  pose proof (co_limit _ _ _ _ _ HC) as HL. pose proof (co_eager _ _ _ _ _ HC) as HE. pose proof (co_abytes _ _ _ _ _ HC) as HAB0.
  destruct HC; constructor; unfold cs'; rewrite ?HMr;
    cbn [a_ss a_maps a_totsz a_ylo a_eager a_vis a_ghost a_abytes a_brk a_fd a_tidset kn] in *; try assumption.
  - fold cs'. lia.
  - fold cs'. rewrite HA. apply MInv_app_r; [exact co_minv0|]. rewrite <- HA. fold cs' in HAB. lia.
  - intros a H1 H2 H3 H4 H5. apply (co_zero0 a H1 H2 H3 H4). destruct H5 as [H5|H5]; [left|right; exact H5].
    unfold in_ghost in H5 |- *. cbn [a_ghost] in H5. rewrite existsb_app in H5. apply orb_false_iff in H5 as [H5 _]. exact H5.
Qed.

Lemma kzero_x_sound0 : forall E M allkn k b off n,
  know_ok SEGS E M allkn ->
  know_ok SEGS E M k -> kzero_x allkn k b off n = true ->
  (forall i, 0 <= i < elenZ E n -> M (Z_to_bv 64 (estart E (SA b off) + i)) = Some (Z_to_bv 8 0))
  /\ 0 <= estart E (SA b off) /\ estart E (SA b off) + elenZ E n <= 2 ^ 64.
Proof using .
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
  { intros A0 B0. split; [|unfold elenZ in *; lia]. intros i Hi.
    replace (bv_unsigned (edenot E b) + off + i) with (bv_unsigned (edenot E zb) + zk + (bv_unsigned (edenot E b) + off - (bv_unsigned (edenot E zb) + zk) + i)) by lia.
    apply Hz. lia. }
  apply orb_prop in H as [H|H].
  - destruct (expr_eqb b zb && Z.leb zk off)%bool eqn:H01; [|discriminate]. apply andb_prop in H01 as [H0 H1].
    apply expr_eqb_eq in H0. apply Z.leb_le in H1. subst zb.
    destruct (xhi allkn n) as [nh|] eqn:Hxh; [|discriminate].
    destruct (xlo allkn zn) as [zl|] eqn:Hxl; [|discriminate]. apply Z.leb_le in H.
    pose proof (xhi_sound SEGS E M allkn n nh Hall Hxh). pose proof (xlo_sound SEGS E M allkn zn zl Hall Hxl).
    apply CORE; unfold elenZ in *; lia.
  - pose proof (xinside_sound SEGS E M allkn b off n zb zk zn Hall H) as [A0 B0].
    unfold estart in A0, B0. cbn [a_base a_off] in A0, B0. apply CORE; lia.
Qed.

Lemma A_bytes_fm_split : forall E (f : expr * expr -> bool) l,
  A_bytes (flat_map (allow1 E) l)
  = A_bytes (flat_map (allow1 E) (List.filter f l)) + A_bytes (flat_map (allow1 E) (List.filter (fun p => negb (f p)) l)).
Proof using .
  intros E f l. induction l as [|p l IH]; cbn [flat_map List.filter]; [reflexivity|].
  rewrite A_bytes_app, IH. destruct (f p); cbn [negb flat_map]; rewrite ?A_bytes_app; lia.
Qed.

Lemma A_bytes_allow1_nonneg : forall E p, 0 <= A_bytes (allow1 E p).
Proof using .
  intros E p. unfold allow1. cbn [A_bytes fst snd].
  pose proof (pagedown_le (uE E (fst p))). pose proof (pageup_ge (uE E (fst p) + uE E (snd p))).
  pose proof (pagedown_le (sh_lo E p)). pose proof (pageup_ge (sh_hi E p)).
  pose proof (u64_range (edenot E (snd p))). unfold sh_lo, sh_hi, uE in *.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
  lia.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma vis_here_eq : forall b n p, vis_here b n p = true -> p = (b, n).
Proof using .
  intros b n [pb pn] H. unfold vis_here in H. cbn [fst snd] in H. apply andb_prop in H as [H1 H2].
  apply expr_eqb_eq in H1. apply expr_eqb_eq in H2. subst. reflexivity.
Qed.

Lemma A_bytes_fm_here : forall E b n l,
  Forall (fun p => p = (b, n)) l -> A_bytes (flat_map (allow1 E) l) = Z.of_nat (length l) * A_bytes (allow1 E (b, n)).
Proof using .
  intros E b n l H. induction l as [|p l IH]; [reflexivity|].
  apply Forall_cons_iff in H as [-> H]. cbn [flat_map length]. rewrite A_bytes_app, (IH H). rewrite Nat2Z.inj_succ. lia.
Qed.

Lemma unvis_sound : forall E cs R FULL model b n cs',
  cs_ok E cs R FULL model -> node_unvis A cs b n = Some cs' -> cs_ok E cs' R FULL model /\ pc cs' = pc cs.
Proof using SHADOW_ok.
  intros E cs R FULL model b n cs' HC H. rewrite node_unvis_eq in H.   unfold node_unvis_ref in H.
  destruct (split_lit b) as [bb bk] eqn:Hsp.
  destruct (shadow_of A (kn cs) b n) as [[sb sk] sn] eqn:Hsh.
  destruct (xhi (kn cs) b) as [bh|] eqn:Hbh; [|discriminate].
  destruct (xhi (kn cs) n) as [nh|] eqn:Hnh; [|discriminate].
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
  match type of H with Some ?x = Some _ => assert (Hcs : cs' = x) by congruence end. subst cs'. clear H.
  split; [|reflexivity].
  repeat match type of Hc with (_ && _)%bool = true => apply andb_prop in Hc as [Hc ?X] end.
  rename Hc into Hex.
  match goal with Hl : Z.leb 3 (ealign (kn cs) b) = true |- _ => apply Z.leb_le in Hl; rename Hl into Hab end.
  match goal with Hl : Z.leb 3 (ealign (kn cs) n) = true |- _ => apply Z.leb_le in Hl; rename Hl into Han end.
  match goal with Hl : flat_x (kn cs) bb bk n = true |- _ => rename Hl into Hfl end.
  match goal with Hl : Z.leb (bh + nh) ATOPMAX = true |- _ => apply Z.leb_le in Hl; rename Hl into Hceil end.
  match goal with Hl : flat_x (kn cs) sb sk sn = true |- _ => rename Hl into Hfls end.
  match goal with Hl : kzero_x (kn cs) (kn cs) sb sk sn = true |- _ => rename Hl into Hkz end.
  match goal with Hl : ranges_apart_x (kn cs) bb bk n (ELit SW_LO) 0 (ELit (KHI - SW_LO)) = true |- _ => rename Hl into Hswap end.
  pose proof (co_know _ _ _ _ _ HC) as HK.
  set (M := Mr E cs model FULL) in *.

  pose proof (xhi_sound SEGS E M (kn cs) b bh HK Hbh) as Hbh'. pose proof (xhi_sound SEGS E M (kn cs) n nh HK Hnh) as Hnh'.
  pose proof (flat_x_sound E M (kn cs) bb bk n HK Hfl) as (F1 & F2 & F3).
  pose proof (split_lit_denot E b bb bk Hsp) as Hbd.
  set (ub := bv_unsigned (edenot E b)) in *. set (un := bv_unsigned (edenot E n)) in *.
  assert (HB : estart E (SA bb bk) = ub).
  { unfold ub. rewrite Hbd. unfold estart. cbn [a_base a_off]. rewrite u64_lit; [reflexivity|]. unfold estart in F1, F2; cbn [a_base a_off] in F1, F2. lia. }
  rewrite HB in *.
  pose proof (shadow_of_val E M (kn cs) b n sb sk sn HK Hsh Hfls) as [HS0 HSn]. fold ub in HS0. fold un in HSn.
  pose proof SHADOW_ok as So; unfold shadow_ok in So. pose proof (u64_range (edenot E b)) as Rb. fold ub in Rb.
  assert (HSS : estart E (SA sb sk) = shadow_off A + ub / 8).
  { rewrite HS0. rewrite Z.mod_small; [lia|]. unfold ATOPMAX in Hceil.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
  set (S := shadow_off A + ub / 8) in *.
  pose proof (ealign_sound SEGS E M (kn cs) b HK) as [Hrb0 Hdb]. pose proof (ealign_sound SEGS E M (kn cs) n HK) as [Hrn0 Hdn].
  fold ub in Hdb. fold un in Hdn.
  assert (D8b : (8 | ub)). { eapply Z.divide_trans; [|exact Hdb]. exists (2 ^ (ealign (kn cs) b - 3)). change 8 with (2 ^ 3). rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  assert (D8n : (8 | un)). { eapply Z.divide_trans; [|exact Hdn]. exists (2 ^ (ealign (kn cs) n - 3)). change 8 with (2 ^ 3). rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  assert (Hshhi : shadow_off A + (ub + un) / 8 = S + un / 8).
  { unfold S. destruct D8b as [qb ->]. destruct D8n as [qn ->].
    rewrite Z.div_mul, <- Z.mul_add_distr_r, !Z.div_mul by lia. lia. }
  pose proof (kzero_x_sound0 E M (kn cs) (kn cs) sb sk sn HK HK Hkz) as (Hzero & _ & _). rewrite HSS, HSn in Hzero.

  assert (GONE : Forall (fun p => p = (b, n)) (List.filter (vis_here b n) (a_vis cs))).
  { apply Forall_forall. intros p Hp. apply filter_In in Hp as [_ Hp]. apply vis_here_eq. exact Hp. }
  set (cs' := ACS _ _ _ _ _ _ _ _ _ _ _).

  assert (ALLOW_sub : forall z, in_allow E cs' z = true -> in_allow E cs z = true).
  { intros z Hz. unfold in_allow, in_vis, in_sh in *. unfold cs' in Hz; cbn [a_vis] in Hz.
    apply orb_true_iff in Hz. apply orb_true_iff.
    destruct Hz as [Hz|Hz]; [left|right]; apply existsb_exists in Hz as [q [Hq Hzq]]; apply filter_In in Hq as [Hq _];
      apply existsb_exists; exists q; split; assumption. }
  assert (ALLOW_eq : forall z, ~ (ub <= z < ub + un) -> ~ (S <= z < S + un / 8) -> in_allow E cs' z = in_allow E cs z).
  { intros z Hz1 Hz2. destruct (in_allow E cs' z) eqn:Ha'; [symmetry; apply ALLOW_sub; exact Ha'|].
    destruct (in_allow E cs z) eqn:Ha; [|reflexivity]. exfalso.
    unfold in_allow, in_vis, in_sh in Ha, Ha'. unfold cs' in Ha'; cbn [a_vis] in Ha'.
    apply orb_false_iff in Ha' as [Hv' Hs'].
    assert (Q : forall q, In q (a_vis cs) -> vis_here b n q = false ->
                 In q (List.filter (fun p => negb (vis_here b n p)) (a_vis cs))).
    { intros q Hq Hh. apply filter_In. split; [exact Hq | rewrite Hh; reflexivity]. }
    apply orb_true_iff in Ha. destruct Ha as [Ha|Ha]; apply existsb_exists in Ha as [q [Hq Hzq]].
    - destruct (vis_here b n q) eqn:Hh.
      + apply vis_here_eq in Hh. subst q. cbn [fst snd] in Hzq. apply andb_prop in Hzq as [Z1 Z2].
        apply Z.leb_le in Z1. apply Z.ltb_lt in Z2. apply Hz1. unfold ub, un. unfold uE in Z1, Z2. lia.
      + assert (X : existsb (fun p => (uE E (fst p) <=? z) && (z <? uE E (fst p) + uE E (snd p)))%bool
                      (List.filter (fun p => negb (vis_here b n p)) (a_vis cs)) = true).
        { apply existsb_exists. exists q. split; [apply Q; assumption | exact Hzq]. }
        rewrite X in Hv'. discriminate.
    - destruct (vis_here b n q) eqn:Hh.
      + apply vis_here_eq in Hh. subst q. apply andb_prop in Hzq as [Z1 Z2].
        apply Z.leb_le in Z1. apply Z.ltb_lt in Z2. unfold sh_lo, sh_hi in Z1, Z2. cbn [fst snd] in Z1, Z2.
        apply Hz2. unfold S. unfold ub, un in *. unfold uE in Z1, Z2. rewrite Hshhi in Z2. unfold S in Z2. lia.
      + assert (X : existsb (fun p => (sh_lo E p <=? z) && (z <? sh_hi E p))%bool
                      (List.filter (fun p => negb (vis_here b n p)) (a_vis cs)) = true).
        { apply existsb_exists. exists q. split; [apply Q; assumption | exact Hzq]. }
        rewrite X in Hs'. discriminate. }
  assert (HID_mono : forall a, hid E cs model a = true -> hid E cs' model a = true).
  { intros a Ha. unfold hid in *. apply orb_true_iff in Ha. apply orb_true_iff. destruct Ha as [Ha|Ha]; [left; exact Ha|right].
    apply negb_true_iff in Ha. apply negb_true_iff. destruct (vis E cs' model a) eqn:Hv; [|reflexivity].
    rewrite (vis_mono E cs' cs model a ALLOW_sub Hv) in Ha. discriminate. }
  assert (HID_eq : forall a, ~ (ub <= bv_unsigned a < ub + un) -> ~ (S <= bv_unsigned a < S + un / 8) ->
                   hid E cs' model a = hid E cs model a).
  { intros a H1 H2. unfold hid, vis. change (a_maps cs') with (a_maps cs). rewrite (ALLOW_eq _ H1 H2). reflexivity. }
  set (M' := Mr E cs' model FULL).
  assert (M_none : forall x, M x = None -> M' x = None).
  { intros x Hx. unfold M, M', Mr, mrestrict in *. destruct (hid E cs model x) eqn:Hh.
    - rewrite (HID_mono x Hh). reflexivity.
    - destruct (hid E cs' model x); [reflexivity | exact Hx]. }
  assert (M_eq : forall x, ~ (ub <= bv_unsigned x < ub + un) -> ~ (S <= bv_unsigned x < S + un / 8) -> M' x = M x).
  { intros x H1 H2. unfold M, M', Mr, mrestrict. rewrite (HID_eq x H1 H2). reflexivity. }

  set (k1 := kn_unfill (kn cs) bb bk n).
  set (Mmid := fun x : word => if ((ub <=? bv_unsigned x) && (bv_unsigned x <? ub + un))%bool then M' x else M x).
  assert (Mmid_out : forall x : word, bv_unsigned x < ub \/ ub + elenZ E n <= bv_unsigned x -> Mmid x = M x).
  { intros x Hx. unfold Mmid. unfold elenZ in Hx. fold un in Hx.
    destruct ((ub <=? bv_unsigned x) && (bv_unsigned x <? ub + un))%bool eqn:Hb; [|reflexivity].
    apply andb_prop in Hb as [Z1 Z2]. apply Z.leb_le in Z1. apply Z.ltb_lt in Z2. lia. }
  assert (IMG : forall lo hi Mx, (forall x, M x = None -> Mx x = None) ->
            kentry_ok SEGS E M (KImg lo hi) -> kentry_ok SEGS E Mx (KImg lo hi)).
  { intros lo hi Mx Hn HKi. cbn [kentry_ok] in *. destruct HKi as (I1 & I2 & I3). split; [exact I1|]. split; [exact I2|].
    intros i Hi. apply Hn. apply I3. exact Hi. }
  assert (Mmid_none : forall x, M x = None -> Mmid x = None).
  { intros x Hx. unfold Mmid. destruct (_ && _)%bool; [apply M_none; exact Hx | exact Hx]. }
  assert (HK1 : know_ok SEGS E Mmid k1).
  { unfold k1, kn_unfill. cbv zeta. apply Forall_forall. intros K HinK. apply filter_In in HinK as [HinK Hkeep].
    pose proof (proj1 (Forall_forall _ _) HK K HinK) as HKK.
    apply orb_prop in Hkeep as [Himg|Hap].
    - destruct K; try discriminate. apply (IMG _ _ Mmid Mmid_none HKK).
    - rewrite kentry_apart_bp_eq in Hap. eapply kentry_apart_keep; [exact HK | exact HKK | exact Hap |]. rewrite HB. exact Mmid_out. }
  assert (HK2 : know_ok SEGS E M' (kn_unfill k1 sb sk sn)).
  { unfold kn_unfill. cbv zeta. apply Forall_forall. intros K HinK. apply filter_In in HinK as [HinK Hkeep].
    pose proof (proj1 (Forall_forall _ _) HK1 K HinK) as HKK.
    assert (HinK0 : In K (kn cs)) by (unfold k1, kn_unfill in HinK; apply filter_In in HinK as [HinK _]; exact HinK).
    apply orb_prop in Hkeep as [Himg|Hap].
    - destruct K; try discriminate. apply (IMG _ _ M' M_none). exact (proj1 (Forall_forall _ _) HK _ HinK0).
    - rewrite kentry_apart_bp_eq in Hap. eapply kentry_apart_keep; [exact HK1 | exact HKK | exact Hap |].
      rewrite HSS, HSn. intros x Hx. unfold Mmid.
      destruct ((ub <=? bv_unsigned x) && (bv_unsigned x <? ub + un))%bool eqn:Hb; [reflexivity|].
      apply M_eq; [|lia]. intros Hin. assert (X : ((ub <=? bv_unsigned x) && (bv_unsigned x <? ub + un))%bool = true); [|rewrite X in Hb; discriminate].
      apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }

  assert (HA : allowA E cs' = flat_map (allow1 E) (List.filter (fun p => negb (vis_here b n p)) (a_vis cs))
                               ++ flat_map (allow1 E) (a_ghost cs) ++ allow1 E (b, n)).
  { unfold allowA, cs'. cbn [a_vis a_ghost]. rewrite !flat_map_app. cbn [flat_map]. rewrite app_nil_r, app_assoc. reflexivity. }
  assert (HA0 : allowA E cs = flat_map (allow1 E) (a_vis cs) ++ flat_map (allow1 E) (a_ghost cs)).
  { unfold allowA. rewrite flat_map_app. reflexivity. }
  assert (HAB : A_bytes (allowA E cs') <= A_bytes (allowA E cs)).
  { rewrite HA, HA0, !A_bytes_app.
    rewrite (A_bytes_fm_split E (fun p => negb (vis_here b n p)) (a_vis cs)).
    assert (FF : List.filter (fun p => negb (negb (vis_here b n p))) (a_vis cs) = List.filter (vis_here b n) (a_vis cs)).
    { apply filter_ext. intros q. apply negb_involutive. }
    rewrite FF, (A_bytes_fm_here E b n _ GONE).
    assert (L1 : (1 <= length (List.filter (vis_here b n) (a_vis cs)))%nat).
    { apply existsb_exists in Hex as [q [Hq Hh]].
      assert (Hin : In q (List.filter (vis_here b n) (a_vis cs))) by (apply filter_In; split; assumption).
      destruct (List.filter (vis_here b n) (a_vis cs)); [destruct Hin | cbn; lia]. }
    pose proof (A_bytes_allow1_nonneg E (b, n)). nia. }
  assert (HPG : forall pg, page_allowedb (allowA E cs) pg = true -> page_allowedb (allowA E cs') pg = true).
  { intros pg Hp. unfold page_allowedb in *. apply existsb_exists in Hp as [iv [Hiv Hpg]]. apply existsb_exists.
    exists iv. split; [|exact Hpg]. rewrite HA. rewrite HA0 in Hiv. rewrite !in_app_iff in *.
    destruct Hiv as [Hiv|Hiv]; [|right; left; exact Hiv].
    apply in_flat_map in Hiv as [q [Hq Hiv]]. destruct (vis_here b n q) eqn:Hh.
    - apply vis_here_eq in Hh. subst q. right; right. exact Hiv.
    - left. apply in_flat_map. exists q. split; [|exact Hiv]. apply filter_In. split; [exact Hq | rewrite Hh; reflexivity]. }
  pose proof (co_minv _ _ _ _ _ HC) as HMI. pose proof (co_abytes _ _ _ _ _ HC) as HAB0. pose proof (co_zero _ _ _ _ _ HC) as HZ0.
  destruct HC; constructor; unfold cs'; cbn [a_ss a_maps a_totsz a_ylo a_eager a_vis a_ghost a_abytes a_brk a_fd a_tidset kn s_regs s_log s_know mk_ss]; try assumption; try reflexivity.
  all: fold cs'.
  all: match goal with
       | |- know_ok _ _ _ _ => change (Mr E cs' model FULL) with M'; exact HK2
       | |- A_bytes _ <= _ => lia
       | |- MInv _ _ => destruct HMI as [N1 N2 N3 N4 N5]; constructor; try assumption; [intros pg Hpg; apply HPG; apply N3; exact Hpg | lia]
       | |- _ => idtac
       end.
    intros a H1 H2 H3 H4 H5.

    assert (NA : ~ (ub <= bv_unsigned a < ub + un)).
    { intros Hin. destruct H5 as [H5|H5].
      - unfold in_ghost in H5. unfold cs' in H5; cbn [a_ghost] in H5. rewrite existsb_app in H5. apply orb_false_iff in H5 as [_ H6].
        cbn [existsb fst snd] in H6. rewrite orb_false_r in H6.
        assert (X : ((uE E b <=? bv_unsigned a) && (bv_unsigned a <? uE E b + uE E n))%bool = true); [|rewrite X in H6; discriminate].
        unfold uE. fold ub un. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
      - pose proof (ranges_apart_x_sound SEGS E M (kn cs) _ _ _ _ _ _ HK Hswap) as X. rewrite HB in X.
        unfold estart, elenZ in X. cbn [a_base a_off edenot] in X. rewrite !u_lit64a in X. fold un in X.
        unfold in_sw, SW_LO, KHI in H5, X. apply andb_prop in H5 as [S1 S2]. apply Z.leb_le in S1. apply Z.ltb_lt in S2.
        rewrite !Z.mod_small in X by lia. lia. }
    assert (H5' : in_ghost E cs (bv_unsigned a) = false \/ in_sw (bv_unsigned a) = true).
    { destruct H5 as [H5|H5]; [left|right; exact H5].
      unfold in_ghost in H5 |- *. unfold cs' in H5; cbn [a_ghost] in H5. rewrite existsb_app in H5. apply orb_false_iff in H5 as [H5 _]. exact H5. }
    destruct (hid E cs model a) eqn:Hh.
    + apply (HZ0 a Hh H2 H3 H4). exact H5'.
    + destruct (Z_le_dec S (bv_unsigned a)) as [L1|L1]; [destruct (Z_lt_dec (bv_unsigned a) (S + un / 8)) as [L2|L2]|].
      *
        pose proof (Hzero (bv_unsigned a - S) ltac:(lia)) as Z0.
        replace (S + (bv_unsigned a - S)) with (bv_unsigned a) in Z0 by lia. rewrite Z_to_bv_bv_unsigned in Z0.
        unfold M, Mr, mrestrict in Z0. rewrite Hh in Z0. exact Z0.
      * rewrite (HID_eq a NA ltac:(lia)) in H1. rewrite Hh in H1. discriminate.
      * rewrite (HID_eq a NA ltac:(lia)) in H1. rewrite Hh in H1. discriminate.
Qed.

Lemma havocbrk_sound : forall E cs R FULL model lo hi cs',
  cs_ok E cs R FULL model -> node_havocbrk nx0 cs lo hi = Some cs' ->
  exists E', (env_agree nx0 E E' /\ env_agree (nxt cs) E E') /\ cs_ok E' cs' R FULL model /\ pc cs' = pc cs.
Proof using SINV_agree argH_agree.
  intros E cs R FULL model lo hi cs' HC H. unfold node_havocbrk in H.
  destruct (xlo (kn cs) (a_brk cs)) as [l|] eqn:Hl; [|discriminate].
  destruct (xhi (kn cs) (a_brk cs)) as [h|] eqn:Hh; [|discriminate].
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
  injection H as <-.
  apply andb_prop in Hc as [Hc H2]. apply andb_prop in Hc as [Hf H1]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  pose proof (xlo_sound SEGS E _ (kn cs) (a_brk cs) l (co_know _ _ _ _ _ HC) Hl) as L1.
  pose proof (xhi_sound SEGS E _ (kn cs) (a_brk cs) h (co_know _ _ _ _ _ HC) Hh) as L2.
  destruct (fresh_ok_parts cs Hf) as (Fsr & Fkn & Fmaps & Fallow & Fbrk & Ffd & Fle).
  set (v := nxt cs). set (E' := ext1 E v (vm_brk (m_vmmaps model))).
  assert (Hag : env_agree v E E') by apply ext1_agree.
  pose proof (cs_ok_agree E E' cs R FULL model Hag Hf HC) as HC'.
  exists E'. split; [split; [eapply env_agree_le; [exact Hag | exact Fle] | exact Hag]|]. split; [|reflexivity].
  assert (Hv : edenot E' (EVar v) = vm_brk (m_vmmaps model)) by (cbn [edenot]; unfold E'; apply ext1_at).
  pose proof (co_brk _ _ _ _ _ HC) as HB0.
  set (cs' := ACS _ _ _ _ _ _ _ _ _ _ _).
  assert (HMr : Mr E' cs' model FULL = Mr E' cs model FULL) by reflexivity.
  assert (HA : allowA E' cs' = allowA E' cs) by reflexivity.
  destruct HC'; constructor; unfold cs'; rewrite ?HMr, ?HA;
    cbn [a_ss a_maps a_totsz a_ylo a_eager a_vis a_ghost a_abytes a_brk a_fd a_tidset kn mk_ss s_regs s_log s_know s_pc s_next] in *;
    try assumption; try reflexivity.
  -   constructor; [|exact co_know0]. cbn [kentry_ok]. rewrite Hv, HB0. lia.
  -   symmetry. exact Hv.
Qed.

Lemma intro_sound : forall E cs R FULL model lo hi cs',
  cs_ok E cs R FULL model -> node_intro nx0 cs lo hi = Some cs' ->
  exists E', (env_agree nx0 E E' /\ env_agree (nxt cs) E E') /\ cs_ok E' cs' R FULL model /\ pc cs' = pc cs.
Proof using SINV_agree argH_agree.
  intros E cs R FULL model lo hi cs' HC H. unfold node_intro in H.
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
  injection H as <-.
  apply andb_prop in Hc as [Hc H3]. apply andb_prop in Hc as [Hc H2]. apply andb_prop in Hc as [Hf H1].
  apply Z.leb_le in H1. apply Z.leb_le in H2. apply Z.ltb_lt in H3.
  destruct (fresh_ok_parts cs Hf) as (Fsr & Fkn & Fmaps & Fallow & Fbrk & Ffd & Fle).
  set (v := nxt cs). set (E' := ext1 E v (Z_to_bv 64 lo)).
  assert (Hag : env_agree v E E') by apply ext1_agree.
  pose proof (cs_ok_agree E E' cs R FULL model Hag Hf HC) as HC'.
  exists E'. split; [split; [eapply env_agree_le; [exact Hag | exact Fle] | exact Hag]|]. split; [|reflexivity].
  assert (Hv : bv_unsigned (edenot E' (EVar v)) = lo).
  { cbn [edenot]. unfold E'. rewrite ext1_at. unfold two64 in H3. apply u_small. lia. }
  set (cs' := with_ss _ _).
  assert (HMr : Mr E' cs' model FULL = Mr E' cs model FULL) by reflexivity.
  assert (HA : allowA E' cs' = allowA E' cs) by reflexivity.
  destruct HC'; constructor; unfold cs'; rewrite ?HMr, ?HA;
    cbn [with_ss a_ss a_maps a_totsz a_ylo a_eager a_vis a_ghost a_abytes a_brk a_fd a_tidset kn mk_ss s_regs s_log s_know s_pc s_next] in *;
    try assumption; try reflexivity.
  -   constructor; [|exact co_know0]. cbn [kentry_ok]. rewrite Hv. lia.
Qed.

Lemma introw_eval_sound : forall E v w e z, bv_unsigned (edenot E (EVar v)) = w -> introw_eval v w e = Some z ->
  bv_unsigned (edenot E e) = z.
Proof using .
  intros E v w e z Hv H. unfold introw_eval in H.
  destruct (eval_closed (AX2.esubst (EVar v) (ELit w) e)) as [z0|] eqn:He; [|discriminate]. injection H as <-.
  assert (Hs : edenot E (ELit w) = edenot E (EVar v)).
  { cbn [edenot] in Hv |- *. apply bv_eq. rewrite u_lit64a, Hv.
    apply Z.mod_small. pose proof (u64_range (ev E v)). lia. }
  rewrite <- (esubst_sound E (EVar v) (ELit w) e Hs). rewrite (eval_closed_sound E _ z0 He). rewrite u_lit64a. reflexivity.
Qed.

Lemma introw_fact_sound : forall E M v w K, bv_unsigned (edenot E (EVar v)) = w -> introw_fact_ok v w K = true ->
  kentry_ok SEGS E M K.
Proof using .
  intros E M v w K Hv H.
  destruct K as [| | | |e m|e lo hi| |[b1 o1] n1 [b2 o2] n2| |]; cbn [introw_fact_ok] in H; try discriminate; cbn [kentry_ok].
  - destruct (introw_eval v w e) as [z|] eqn:Hz; [|discriminate].
    rewrite (introw_eval_sound E v w e z Hv Hz). apply andb_prop in H as [H1 H2]. apply Z.ltb_lt in H1. apply Z.eqb_eq in H2.
    split; assumption.
  - destruct (introw_eval v w e) as [z|] eqn:Hz; [|discriminate].
    rewrite (introw_eval_sound E v w e z Hv Hz). apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
    split; assumption.
  - destruct (introw_eval v w b1) as [x1|] eqn:H1; [|discriminate].
    destruct (introw_eval v w n1) as [l1|] eqn:H2; [|discriminate].
    destruct (introw_eval v w b2) as [x2|] eqn:H3; [|discriminate].
    destruct (introw_eval v w n2) as [l2|] eqn:H4; [|discriminate].
    unfold estart, elenZ. cbn [a_base a_off].
    rewrite (introw_eval_sound E v w b1 x1 Hv H1), (introw_eval_sound E v w n1 l1 Hv H2),
            (introw_eval_sound E v w b2 x2 Hv H3), (introw_eval_sound E v w n2 l2 Hv H4).
    apply orb_prop in H as [H|H]; apply Z.leb_le in H; [left|right]; lia.
Qed.

Lemma introw_sound : forall E cs R FULL model w fs cs',
  cs_ok E cs R FULL model -> node_introw nx0 cs w fs = Some cs' ->
  exists E', (env_agree nx0 E E' /\ env_agree (nxt cs) E E') /\ cs_ok E' cs' R FULL model /\ pc cs' = pc cs.
Proof using SINV_agree argH_agree.
  intros E cs R FULL model w fs cs' HC H. unfold node_introw in H.
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
  injection H as <-.
  apply andb_prop in Hc as [Hc Hfs]. apply andb_prop in Hc as [Hc H3]. apply andb_prop in Hc as [Hf H1].
  apply Z.leb_le in H1. apply Z.ltb_lt in H3.
  destruct (fresh_ok_parts cs Hf) as (Fsr & Fkn & Fmaps & Fallow & Fbrk & Ffd & Fle).
  set (v := nxt cs) in *. set (E' := ext1 E v (Z_to_bv 64 w)).
  assert (Hag : env_agree v E E') by apply ext1_agree.
  pose proof (cs_ok_agree E E' cs R FULL model Hag Hf HC) as HC'.
  exists E'. split; [split; [eapply env_agree_le; [exact Hag | exact Fle] | exact Hag]|]. split; [|reflexivity].
  assert (Hv : bv_unsigned (edenot E' (EVar v)) = w).
  { cbn [edenot]. unfold E'. rewrite ext1_at. unfold two64 in H3. apply u_small. lia. }
  set (cs' := with_ss _ _).
  assert (HMr : Mr E' cs' model FULL = Mr E' cs model FULL) by reflexivity.
  assert (HA : allowA E' cs' = allowA E' cs) by reflexivity.
  destruct HC'; constructor; unfold cs'; rewrite ?HMr, ?HA;
    cbn [with_ss a_ss a_maps a_totsz a_ylo a_eager a_vis a_ghost a_abytes a_brk a_fd a_tidset kn mk_ss s_regs s_log s_know s_pc s_next] in *;
    try assumption; try reflexivity.
  -   apply Forall_app. split; [|exact co_know0].
    apply Forall_forall. intros K HK. apply (introw_fact_sound E' _ v w K Hv).
    exact (proj1 (forallb_forall _ _) Hfs K HK).
Qed.

Section Rename.
  Variable m : list (nat * nat).
  Variables fw bw : list (option nat).
  Hypothesis Hfw : mk_fwd m = Some fw.
  Hypothesis Hbw : mk_bwd m = Some bw.

  Lemma mk_fwd_spec_gen : forall m0 t, mk_fwd m0 = Some t -> forall s d, nt_get t s = Some d <-> In (s, d) m0.
  Proof using .
    induction m0 as [|[s0 d0] rest IH]; intros t H s d; cbn [mk_fwd] in H.
    - injection H as <-. unfold nt_get. cbn. split; [destruct s; discriminate | tauto].
    - destruct (mk_fwd rest) as [t0|] eqn:E0; [|discriminate].
      destruct (nt_get t0 s0) eqn:Eg; [discriminate|]. injection H as <-.
      rewrite nt_get_set. specialize (IH t0 eq_refl).
      destruct (Nat.eqb_spec s s0) as [->|NE].
      + split.
        * intros X. injection X as <-. left. reflexivity.
        * intros [X|X]; [congruence|]. apply IH in X. congruence.
      + rewrite IH. cbn. split; [tauto|]. intros [X|X]; [congruence|exact X].
  Qed.
  Lemma mk_bwd_spec_gen : forall m0 t, mk_bwd m0 = Some t -> forall s d, nt_get t d = Some s <-> In (s, d) m0.
  Proof using .
    induction m0 as [|[s0 d0] rest IH]; intros t H s d; cbn [mk_bwd] in H.
    - injection H as <-. unfold nt_get. cbn. split; [destruct d; discriminate | tauto].
    - destruct (mk_bwd rest) as [t0|] eqn:E0; [|discriminate].
      destruct (nt_get t0 d0) eqn:Eg; [discriminate|]. injection H as <-.
      rewrite nt_get_set. specialize (IH t0 eq_refl).
      destruct (Nat.eqb_spec d d0) as [->|NE].
      + split.
        * intros X. injection X as <-. left. reflexivity.
        * intros [X|X]; [congruence|]. apply IH in X. congruence.
      + rewrite IH. cbn. split; [tauto|]. intros [X|X]; [congruence|exact X].
  Qed.
  Lemma fw_in : forall s d, nt_get fw s = Some d <-> In (s, d) m.
  Proof using Hfw. exact (mk_fwd_spec_gen m fw Hfw). Qed.
  Lemma bw_in : forall s d, nt_get bw d = Some s <-> In (s, d) m.
  Proof using Hbw. exact (mk_bwd_spec_gen m bw Hbw). Qed.

  Definition ren_env (E : env) : env :=
    Env (fun w => match nt_get bw w with Some s => ev E s | None => ev E w end) (eb E).
  Definition ren_ok (v : nat) : bool :=
    match nt_get fw v with Some _ => true | None => match nt_get bw v with Some _ => false | None => true end end.

  Lemma edenot_rename : forall E e, evars_all ren_ok e = true -> edenot (ren_env E) (erename fw e) = edenot E e.
  Proof using Hbw Hfw.
    intros E e. induction e; cbn [evars_all erename edenot]; intros H;
      try reflexivity;
      try (apply andb_prop in H as [H1 H2]; rewrite (IHe1 H1), (IHe2 H2); reflexivity);
      try (rewrite (IHe H); reflexivity).
    unfold ren_ok in H. destruct (nt_get fw n) as [d|] eqn:Ef.
    - cbn [edenot ren_env ev]. destruct (nt_get bw d) as [s|] eqn:Eb.
      + apply bw_in in Eb. apply fw_in in Ef. pose proof (proj2 (fw_in _ _) Eb) as Ef'.
        assert (s = n) by (apply bw_in in Eb; apply bw_in in Ef; congruence). subst s. reflexivity.
      + exfalso. apply fw_in in Ef. apply (proj2 (bw_in _ _)) in Ef. congruence.
    - cbn [edenot ren_env ev]. destruct (nt_get bw n) as [s|] eqn:Eb; [discriminate|reflexivity].
  Qed.
End Rename.

Section RenameCS.
  Variable m : list (nat * nat).
  Variables fw bw : list (option nat).
  Hypothesis Hfw : mk_fwd m = Some fw.
  Hypothesis Hbw : mk_bwd m = Some bw.
  Variable gb : nat.
  Hypothesis Hgb : (nx0 <= gb)%nat.
  Hypothesis Hm : forallb (fun p => Nat.leb gb (fst p) && Nat.leb gb (snd p)) m = true.

  Let ER := edenot_rename m fw bw Hfw Hbw.

  Lemma ren_agree : forall E, env_agree gb E (ren_env bw E).
  Proof using Hbw Hm.
    intros E. split; [|reflexivity]. intros n Hn. cbn [ren_env ev].
    destruct (nt_get bw n) as [s|] eqn:Eb; [|reflexivity].
    apply (bw_in m bw Hbw) in Eb. exfalso.
    pose proof (proj1 (forallb_forall _ _) Hm (s, n) Eb) as X. cbn [fst snd] in X.
    apply andb_prop in X as [_ X]. apply Nat.leb_le in X. clear Hgb. lia.
  Qed.

  Lemma uE_rename : forall E e, evars_all (ren_ok fw bw) e = true -> uE (ren_env bw E) (erename fw e) = uE E e.
  Proof using ER. intros. unfold uE. rewrite (ER E e H). reflexivity. Qed.

  Lemma regs_ok_rename : forall E sr R, forallb (evars_all (ren_ok fw bw)) sr = true -> regs_ok E sr R -> regs_ok (ren_env bw E) (map (erename fw) sr) R.
  Proof using ER.
    intros E sr R Hsr HR r. rewrite (HR r). unfold sr_get. destruct (bv_eqb r 0); [reflexivity|].
    revert Hsr. generalize (ridx r) as i. clear HR r.
    induction sr as [|e t IH]; intros i Hsr; [destruct i; reflexivity|].
    cbn [forallb] in Hsr. apply andb_prop in Hsr as [He Ht].
    destruct i as [|i]; cbn [map nth]; [symmetry; exact (ER E e He) | apply IH; exact Ht].
  Qed.

  Lemma eb_ren : forall E, eb (ren_env bw E) = eb E.
  Proof using . reflexivity. Qed.

  Lemma kentry_ok_rename : forall E M K, kvars_all (ren_ok fw bw) K = true -> kentry_ok SEGS E M K -> kentry_ok SEGS (ren_env bw E) M (krename fw K).
  Proof using ER.
    intros E M K HK Hk.
    destruct K as [[ab ak] w v|[ab ak] n|[ab ak] n k|lo hi|ae am|re rlo rhi|[ab ak] wn|[b1 k1] dn1 [b2 k2] dn2|[ab ak] n fc|[ab ak] n];
      unfold krename, arename in *; cbn [kvars_all kentry_ok a_base a_off] in *;
      repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H as [? H] end;
      unfold flat, estart, elenZ, adenot in *; cbn [a_base a_off] in *;
      rewrite ?eb_ren; rewrite ?(ER E) by assumption; exact Hk.
  Qed.

  Lemma know_ok_rename : forall E M k, forallb (kvars_all (ren_ok fw bw)) k = true ->
    know_ok SEGS E M k -> know_ok SEGS (ren_env bw E) M (map (krename fw) k).
  Proof using ER.
    intros E M k. induction k as [|K rest IH]; intros Hv Hk; [constructor|].
    cbn [forallb] in Hv. apply andb_prop in Hv as [H1 H2]. apply Forall_cons_iff in Hk as [HK Hr].
    cbn [map]. constructor; [apply kentry_ok_rename; assumption | apply IH; assumption].
  Qed.

  Definition pvars_all (l : list (expr * expr)) : bool :=
    forallb (fun p => evars_all (ren_ok fw bw) (fst p) && evars_all (ren_ok fw bw) (snd p)) l.

  Lemma allowA_rename : forall E cs nx,
    pvars_all (a_vis cs) = true -> pvars_all (a_ghost cs) = true ->
    allowA (ren_env bw E) (rename_cs fw cs nx) = allowA E cs.
  Proof using ER.
    intros E cs nx Hv Hg. unfold allowA. cbn [rename_cs a_vis a_ghost]. rewrite <- map_app, !flat_map_concat_map, map_map. f_equal.
    apply map_ext_in. intros p Hin.
    assert (Hp : (evars_all (ren_ok fw bw) (fst p) && evars_all (ren_ok fw bw) (snd p))%bool = true).
    { apply in_app_iff in Hin as [Hin|Hin]; [exact (proj1 (forallb_forall _ _) Hv p Hin) | exact (proj1 (forallb_forall _ _) Hg p Hin)]. }
    apply andb_prop in Hp as [H1 H2].
    unfold allow1, sh_lo, sh_hi, prename. cbn [fst snd]. rewrite !(uE_rename E) by assumption. reflexivity.
  Qed.

  Lemma existsb_map : forall (X Y : Type) (f : X -> Y) (P : Y -> bool) l, existsb P (map f l) = existsb (fun x => P (f x)) l.
  Proof. intros X Y f P l. induction l as [|x r IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
  Lemma existsb_ext_in : forall (X : Type) (P Q : X -> bool) l, (forall x, In x l -> P x = Q x) -> existsb P l = existsb Q l.
  Proof using . intros X P Q l H. induction l as [|x r IH]; [reflexivity|]. cbn. rewrite (H x (or_introl eq_refl)), IH; [reflexivity|]. intros y Hy. apply H. right. exact Hy. Qed.

  Lemma in_allow_rename : forall E cs nx, pvars_all (a_vis cs) = true ->
    in_allow (ren_env bw E) (rename_cs fw cs nx) = in_allow E cs.
  Proof using ER.
    intros E cs nx Hv. apply functional_extensionality. intros z. unfold in_allow, in_vis, in_sh. cbn [rename_cs a_vis].
    rewrite !existsb_map. f_equal; apply existsb_ext_in; intros p Hin;
      pose proof (proj1 (forallb_forall _ _) Hv p Hin) as Hp; apply andb_prop in Hp as [H1 H2];
      unfold sh_lo, sh_hi, prename; cbn [fst snd]; rewrite !(uE_rename E) by assumption; reflexivity.
  Qed.

  Lemma in_ghost_rename : forall E cs nx, pvars_all (a_ghost cs) = true ->
    in_ghost (ren_env bw E) (rename_cs fw cs nx) = in_ghost E cs.
  Proof using ER.
    intros E cs nx Hg. apply functional_extensionality. intros z. unfold in_ghost. cbn [rename_cs a_ghost].
    rewrite existsb_map. apply existsb_ext_in. intros p Hin.
    pose proof (proj1 (forallb_forall _ _) Hg p Hin) as Hp. apply andb_prop in Hp as [H1 H2].
    unfold prename. cbn [fst snd]. rewrite !(uE_rename E) by assumption. reflexivity.
  Qed.

  Lemma hid_rename : forall E cs nx model, pvars_all (a_vis cs) = true ->
    hid (ren_env bw E) (rename_cs fw cs nx) model = hid E cs model.
  Proof using ER Hgb Hm argH_agree.
    intros E cs nx model Hv. apply functional_extensionality. intros a. unfold hid, vis.
    rewrite (in_allow_rename E cs nx Hv). rewrite <- (argH_agree E (ren_env bw E) a); [reflexivity|].
    eapply env_agree_le; [apply ren_agree | exact Hgb].
  Qed.

  Lemma maps_match_rename : forall E ms l,
    forallb (fun m0 => evars_all (ren_ok fw bw) (am_base m0) && evars_all (ren_ok fw bw) (am_len m0)) ms = true ->
    maps_match E ms l -> maps_match (ren_env bw E) (map (mrename fw) ms) l.
  Proof using ER.
    intros E ms. induction ms as [|[mb ml mk] ms IH]; intros l H HM; cbn [maps_match map] in *; [exact HM|].
    cbn [forallb am_base am_len] in H. apply andb_prop in H as [Hm0 Hr]. apply andb_prop in Hm0 as [H1 H2].
    unfold mrename, is_fog, amap_den in *. cbn [am_kind am_base am_len] in *.
    rewrite ?(uE_rename E) by assumption. rewrite ?(ER E) by assumption.
    destruct (is_tok_kind mk).
    - destruct HM as [HM|(iv & l' & -> & Hsz & HM)]; [left; exact (IH _ Hr HM) | right].
      exists iv, l'. split; [reflexivity|]. split; [exact Hsz | exact (IH _ Hr HM)].
    - destruct HM as (l' & -> & HM). exists l'. split; [reflexivity | exact (IH _ Hr HM)].
  Qed.

  Lemma holes_rename : forall E y l ms,
    forallb (fun m0 => evars_all (ren_ok fw bw) (am_base m0) && evars_all (ren_ok fw bw) (am_len m0)) ms = true ->
    Forall (hole_ok E y l) ms -> Forall (hole_ok (ren_env bw E) y l) (map (mrename fw) ms).
  Proof using ER.
    intros E y l ms H HF. apply Forall_forall. intros m0 Hin Hk. apply in_map_iff in Hin as (m1 & <- & Hin).
    pose proof (proj1 (forallb_forall _ _) H m1 Hin) as Hmm. apply andb_prop in Hmm as [H1 H2].
    unfold hole_ok, is_hole, mrename in *. cbn [am_base am_len am_kind] in *. rewrite !(uE_rename E) by assumption.
    exact (proj1 (Forall_forall _ _) HF m1 Hin Hk).
  Qed.

  Lemma fds_ok_rename : forall E f model,
    match f with FdFile _ l o => evars_all (ren_ok fw bw) l && evars_all (ren_ok fw bw) o | _ => true end%bool = true ->
    fds_ok E f model -> fds_ok (ren_env bw E) (frename fw f) model.
  Proof using ER.
    intros E f model Hv H. destruct f as [|k len off|]; try exact H.
    apply andb_prop in Hv as [Hl Ho]. cbn [frename].
    destruct H as [p [c (H1 & H2 & H3 & H4 & H5)]]. exists p, c.
    rewrite !(uE_rename E) by assumption. rewrite !(ER E) by assumption. rewrite eb_ren. repeat split; assumption.
  Qed.

  Lemma cs_ok_rename : forall E cs R FULL model nx,
    csvars_all (ren_ok fw bw) cs = true -> s_log (a_ss cs) = [] ->
    cs_ok E cs R FULL model -> cs_ok (ren_env bw E) (rename_cs fw cs nx) R FULL model.
  Proof using ER Hgb Hm SINV_agree argH_agree.
    intros E cs R FULL model nx Hv Hlog HC.
    unfold csvars_all in Hv.
    apply andb_prop in Hv as [Hv Hfd]. apply andb_prop in Hv as [Hv Hbrk]. apply andb_prop in Hv as [Hv Hgh].
    apply andb_prop in Hv as [Hv Hvis]. apply andb_prop in Hv as [Hv Hmaps]. apply andb_prop in Hv as [Hregs Hkn].
    pose proof (hid_rename E cs nx model Hvis) as HH.
    pose proof (allowA_rename E cs nx Hvis Hgh) as HA.
    assert (HMr : Mr (ren_env bw E) (rename_cs fw cs nx) model FULL = Mr E cs model FULL) by (unfold Mr; rewrite HH; reflexivity).
    destruct HC; constructor; cbn [rename_cs a_ss a_maps a_totsz a_ylo a_eager a_vis a_ghost a_abytes a_brk a_fd a_tidset kn mk_ss s_regs s_log s_know s_pc s_next] in *;
      rewrite ?HA, ?HMr; try assumption.
    - apply regs_ok_rename; assumption.
    - reflexivity.
    - apply know_ok_rename; assumption.
    - apply fds_ok_rename; assumption.
    - apply maps_match_rename; assumption.
    - apply holes_rename; assumption.
    -   apply Forall_forall. intros m0 Hin Hk. apply in_map_iff in Hin as (m1 & <- & Hin).
      pose proof (proj1 (forallb_forall _ _) Hmaps m1 Hin) as Hmm. apply andb_prop in Hmm as [H1 H2].
      unfold amap_den, mrename in *. cbn [am_base am_len am_kind] in *. rewrite !(ER E) by assumption.
      exact (proj1 (Forall_forall _ _) co_none0 m1 Hin Hk).
    -   apply Forall_forall. intros m0 Hin Hk a Ha. apply in_map_iff in Hin as (m1 & <- & Hin).
      pose proof (proj1 (forallb_forall _ _) Hmaps m1 Hin) as Hmm. apply andb_prop in Hmm as [H1 H2].
      unfold mrename in *. cbn [am_base am_len am_kind] in *. rewrite !(ER E) in Ha by assumption.
      exact (proj1 (Forall_forall _ _) co_kinds0 m1 Hin Hk a Ha).
    - rewrite (ER E) by assumption. assumption.
    - intros a. rewrite HH, (in_ghost_rename E cs nx Hgh). exact (co_zero0 a).
    - eapply SINV_agree; [eapply env_agree_le; [apply ren_agree | exact Hgb] | assumption].
    -   intros E2 Hag2. apply co_isp0.
      eapply env_agree_trans; [eapply env_agree_le; [apply ren_agree | exact Hgb] | exact Hag2].
    -   intros a Ha. apply co_argh0.
      rewrite (argH_agree E (ren_env bw E) a) by (eapply env_agree_le; [apply ren_agree | exact Hgb]). exact Ha.
  Qed.
End RenameCS.

Lemma rename_sound : forall gb E cs R FULL model m cs',
  (nx0 <= gb)%nat -> cs_ok E cs R FULL model -> node_rename gb cs m = Some cs' ->
  exists E', env_agree gb E E' /\ cs_ok E' cs' R FULL model /\ pc cs' = pc cs.
Proof using SINV_agree argH_agree.
  intros gb E cs R FULL model m cs' Hgb HC H. unfold node_rename in H.
  destruct (forallb (fun p => Nat.leb gb (fst p) && Nat.leb gb (snd p)) m) eqn:Hm; [|discriminate].
  destruct (mk_fwd m) as [fw|] eqn:Hfw; [|discriminate].
  destruct (mk_bwd m) as [bw|] eqn:Hbw; [|discriminate].
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
  injection H as <-. apply andb_prop in Hc as [Hv Hlog].
  exists (ren_env bw E). split; [exact (ren_agree m bw Hbw gb Hm E)|]. split; [|reflexivity].
  match goal with |- cs_ok _ (with_ss _ (mk_ss _ _ _ ?NX)) _ _ _ =>
    change (cs_ok (ren_env bw E) (rename_cs fw cs NX) R FULL model) end.
  apply (cs_ok_rename m fw bw Hfw Hbw gb Hgb Hm); [exact Hv | exact (co_log _ _ _ _ _ HC) | exact HC].
Qed.

Lemma compact_sound : forall gb E cs R FULL model cs',
  (nx0 <= gb)%nat -> cs_ok E cs R FULL model -> node_compact gb cs = Some cs' ->
  exists E', env_agree gb E E' /\ cs_ok E' cs' R FULL model /\ pc cs' = pc cs.
Proof using SINV_agree argH_agree. intros gb E cs R FULL model cs' Hgb HC H. unfold node_compact in H. eapply rename_sound; eassumption. Qed.

Lemma abstractcell_sound : forall E cs R FULL model b n cs',
  cs_ok E cs R FULL model -> node_abstractcell A cs b n = Some cs' -> cs_ok E cs' R FULL model /\ pc cs' = pc cs.
Proof using HULL_ok SEGS_in_hull.
  intros E cs R FULL model b n cs' HC H. unfold node_abstractcell in H.
  destruct (split_lit b) as [bb bo]. cbv zeta in H.
  destruct (kunk_covered A (kn cs) (KUnk (SA bb bo) (ELit n))) eqn:Hcov; [|discriminate].
  injection H as <-. split; [|apply pc_set_kn].
  apply cs_ok_set_kn; [exact HC|]. constructor.
  - eapply kunk_covered_sound; [exact (co_know _ _ _ _ _ HC) | exact Hcov].
  - eapply know_ok_cutout; [exact (co_know _ _ _ _ _ HC) | intros; reflexivity].
Qed.

Lemma hw_apply_true_incl : forall r a x K, In K (hw_apply r a x true) -> In K r.
Proof using .
  induction r as [|X r IH]; intros a x K H; [exact H|]. cbn [hw_apply] in H.
  destruct X as [a' w v| | | | | | | | |]; cbn in H;
    try (destruct H as [H|H]; [left; exact H | right; eapply IH; exact H]).
  destruct (saddr_eqb a' a); [right; eapply IH; exact H|].
  destruct H as [H|H]; [left; exact H | right; eapply IH; exact H].
Qed.

Lemma hw_apply_true_vars : forall r a x b, AP.kn_vars_lt b r = true -> AP.kn_vars_lt b (hw_apply r a x true) = true.
Proof using .
  induction r as [|X r IH]; intros a x b H; [reflexivity|]. cbn [AP.kn_vars_lt] in H. apply andb_prop in H as [HX Hr].
  cbn [hw_apply]. destruct X as [a' w v| | | | | | | | |]; cbn [AP.kn_vars_lt]; rewrite ?HX, ?(IH a x b Hr); try reflexivity.
  destruct (saddr_eqb a' a); [exact (IH a x b Hr)|]. cbn [AP.kn_vars_lt]. rewrite HX, (IH a x b Hr). reflexivity.
Qed.

Lemma hw_apply_ok : forall E M k a x,
  know_ok SEGS E M k -> AP.kn_vars_lt x k = true ->
  know_ok SEGS (upd E x (edenot E (hw_val k a))) M (hw_apply k a x false)
  /\ AP.kn_vars_lt (Datatypes.S x) (hw_apply k a x false) = true.
Proof using .
  intros E M k a x. induction k as [|X r IH]; intros HK Hv.
  - split; [constructor | reflexivity].
  - apply Forall_cons_iff in HK as [HX Hr]. cbn [AP.kn_vars_lt] in Hv. apply andb_prop in Hv as [HvX Hvr].
    assert (AG : forall e, env_agree x E (upd E x e)) by (intros; apply upd_agree).
    assert (KEEP : forall e, kentry_ok SEGS (upd E x e) M X).
    { intros e. apply (@Forall_inv _ (kentry_ok SEGS (upd E x e) M) X []).
      eapply (know_ok_agree' x); [apply AG | | constructor; [exact HX | constructor]].
      cbn [AP.kn_vars_lt]. rewrite HvX. reflexivity. }
    assert (KEEPV : AP.kentry_vars_lt (Datatypes.S x) X = true) by (eapply kentry_vars_lt_mono; [exact HvX | lia]).
    cbn [hw_apply hw_val].
    destruct X as [a' w v| | | | | | | | |];
      try (destruct (IH Hr Hvr) as [IH1 IH2]; split; [constructor; [apply KEEP | exact IH1] | cbn [AP.kn_vars_lt]; rewrite KEEPV, IH2; reflexivity]).
    destruct (saddr_eqb a' a) eqn:Hs.
    +
      split.
      * constructor.
        -- cbn [kentry_ok] in HX |- *. destruct HX as (Hw & Hf & Hrd).
           cbn [AP.kentry_vars_lt AP.saddr_vars_lt] in HvX. apply andb_prop in HvX as [Hva Hvv].
           assert (Ea : adenot (upd E x (edenot E v)) a' = adenot E a').
           { unfold adenot. rewrite <- (edenot_agree' x E _ (a_base a') (AG _) Hva). reflexivity. }
           assert (Es : estart (upd E x (edenot E v)) a' = estart E a').
           { unfold estart. rewrite <- (edenot_agree' x E _ (a_base a') (AG _) Hva). reflexivity. }
           split; [exact Hw|]. split; [unfold flat in *; rewrite ?Es; exact Hf|].
           rewrite Ea. cbn [edenot]. rewrite upd_at. exact Hrd.
        -- eapply (know_ok_agree' x); [apply AG | apply hw_apply_true_vars; exact Hvr |].
           apply Forall_forall. intros K HK'. apply hw_apply_true_incl in HK'. exact (proj1 (Forall_forall _ _) Hr K HK').
      * cbn [AP.kn_vars_lt AP.kentry_vars_lt]. cbn [AP.kentry_vars_lt] in KEEPV. apply andb_prop in KEEPV as [Ka _].
        rewrite Ka. cbn [AP.expr_vars_lt]. replace (Nat.ltb x (Datatypes.S x)) with true by (symmetry; apply Nat.ltb_lt; lia). cbn [andb].
        eapply kn_vars_lt_mono'; [apply hw_apply_true_vars; exact Hvr | lia].
    + destruct (IH Hr Hvr) as [IH1 IH2]. split; [constructor; [apply KEEP | exact IH1] | cbn [AP.kn_vars_lt]; rewrite KEEPV, IH2; reflexivity].
Qed.

Lemma hw_go_ok : forall bs E M k x,
  know_ok SEGS E M k -> AP.kn_vars_lt x k = true ->
  exists E', env_agree x E E' /\ know_ok SEGS E' M (hw_go k bs x) /\ AP.kn_vars_lt (x + length bs)%nat (hw_go k bs x) = true.
Proof using .
  induction bs as [|b r IH]; intros E M k x HK Hv.
  - exists E. split; [apply env_agree_refl|]. cbn [hw_go length]. rewrite Nat.add_0_r. split; assumption.
  - cbn [hw_go length]. destruct (hw_apply_ok E M k (sa_of b) x HK Hv) as [H1 H2].
    destruct (IH _ M _ (Datatypes.S x) H1 H2) as (E' & Hag & HK' & Hv').
    exists E'. split; [|split; [exact HK' | rewrite <- Nat.add_succ_comm; exact Hv']].
    apply (env_agree_trans _ _ (upd E x (edenot E (hw_val k (sa_of b)))) _); [apply upd_agree | eapply env_agree_le; [exact Hag | lia]].
Qed.

Lemma havocwords_sound : forall E cs R FULL model bs cs',
  cs_ok E cs R FULL model -> node_havocwords nx0 cs bs = Some cs' ->
  exists E', (env_agree nx0 E E' /\ env_agree (nxt cs) E E') /\ cs_ok E' cs' R FULL model /\ pc cs' = pc cs.
Proof using SINV_agree argH_agree.
  intros E cs R FULL model bs cs' HC H. unfold node_havocwords in H.
  destruct (fresh_ok nx0 cs) eqn:Hf; [|discriminate]. injection H as <-.
  destruct (fresh_ok_parts cs Hf) as (Fsr & Fkn & Fmaps & Fallow & Fbrk & Ffd & Fle).
  destruct (hw_go_ok bs E (Mr E cs model FULL) (kn cs) (nxt cs) (co_know _ _ _ _ _ HC)) as (E' & Hag & HK' & _).
  { rewrite kn_vars_lt_eq. rewrite <- kn_vars_lt_eq. exact Fkn. }
  exists E'. split; [split; [eapply env_agree_le; [exact Hag | exact Fle] | exact Hag]|]. split; [|reflexivity].
  pose proof (cs_ok_agree E E' cs R FULL model Hag Hf HC) as HC2.
  replace (with_ss cs (mk_ss (s_pc (a_ss cs)) (s_regs (a_ss cs)) (hw_go (s_know (a_ss cs)) bs (s_next (a_ss cs))) (s_next (a_ss cs) + length bs)))
    with (set_kn (bump cs (length bs)) (hw_go (kn cs) bs (nxt cs))) by reflexivity.
  apply cs_ok_set_kn.
  - destruct HC2; constructor; cbn [bump with_ss a_ss mk_ss s_regs s_log s_know kn a_maps a_totsz a_ylo a_eager a_vis a_abytes a_brk a_fd a_tidset];
      try assumption; reflexivity.
  - unfold Mr. change (hid E' (bump cs (length bs)) model) with (hid E' cs model).
    rewrite (hid_agree (nxt cs) E E' cs model Hag Fle Fallow). exact HK'.
Qed.

Lemma havoccell_sound : forall E cs R FULL model b n cs',
  cs_ok E cs R FULL model -> node_havoccell SEGS nx0 cs b n = Some cs' ->
  exists E', (env_agree nx0 E E' /\ env_agree (nxt cs) E E') /\ cs_ok E' cs' R FULL model /\ pc cs' = pc cs.
Proof using SINV_agree argH_agree.
  intros E cs R FULL model b n cs' HC H. unfold node_havoccell in H.
  destruct (split_lit b) as [bb bo] eqn:Hsl.
  destruct (fresh_ok nx0 cs && Nat.leb 1 n && Nat.leb n 8 && AP.expr_vars_lt (nxt cs) bb
            && kn_readable SEGS (kn cs) (kn cs) bb bo n)%bool eqn:Ht; [|discriminate].
  injection H as <-.
  repeat match type of Ht with (_ && _)%bool = true => apply andb_prop in Ht as [Ht ?X] end.
  rename Ht into Hf. rename X into Hrd. rename X0 into Hvb. rename X1 into H8. rename X2 into H1.
  apply Nat.leb_le in H1. apply Nat.leb_le in H8.
  destruct (fresh_ok_parts cs Hf) as (Fsr & Fkn & Fmaps & Fallow & Fbrk & Ffd & Fle).
  pose proof (co_know _ _ _ _ _ HC) as HK.
  destruct (kn_readable_sound SEGS E _ (kn cs) _ (kn cs) bb bo n HK HK H1 H8 Hrd) as (Hfl & bs & Hbs & Hlen).
  set (w := Z_to_bv 64 (bytes_le_to_Z bs)).
  set (E' := upd E (nxt cs) w).
  assert (Hag : env_agree (nxt cs) E E') by (apply upd_agree).
  exists E'. split; [split; [eapply env_agree_le; [exact Hag | exact Fle] | exact Hag]|]. split; [|reflexivity].
  pose proof (cs_ok_agree E E' cs R FULL model Hag Hf HC) as HC2.
  unfold add_kn. apply cs_ok_set_kn.
  - destruct HC2; constructor; cbn [bump with_ss a_ss mk_ss s_regs s_log s_know kn a_maps a_totsz a_ylo a_eager a_vis a_ghost a_abytes a_brk a_fd a_tidset];
      try assumption; reflexivity.
  - unfold Mr. change (hid E' (bump cs 1) model) with (hid E' cs model).
    change (kn (bump cs 1)) with (kn cs).
    constructor.
    + cbn [kentry_ok]. split; [exact H8|].
      assert (Ea : adenot E' (SA bb bo) = adenot E (SA bb bo)).
      { unfold adenot. f_equal. symmetry. apply (edenot_agree' (nxt cs) E E' bb Hag Hvb). }
      assert (Fa : flat E' (SA bb bo) (Z.of_nat n)).
      { unfold flat, estart in *. cbn [a_base a_off] in *. rewrite <- (edenot_agree' (nxt cs) E E' bb Hag Hvb). exact Hfl. }
      split; [exact Fa|].
      rewrite Ea. unfold Mr in Hbs.
      rewrite (hid_agree (nxt cs) E E' cs model Hag Fle Fallow).
      rewrite Hbs. f_equal. cbn [edenot]. unfold E'. rewrite upd_at. unfold w.
      unfold word_to_le_bytes.
      pose proof (AX2S.bytes_le_to_Z_bound bs) as Bb.
      assert (2 ^ (8 * Z.of_nat (length bs)) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
      rewrite u64_lit by lia. rewrite <- Hlen. symmetry. apply Z_to_le_bytes_to_Z.
    + exact (co_know _ _ _ _ _ HC2).
Qed.

Lemma respell_ok_sound : forall E M k a e,
  know_ok SEGS E M k -> respell_ok k a e = true -> edenot E a = edenot E e.
Proof using .
  intros E M k a e HK H. unfold respell_ok in H.
  destruct (decide_branch k BC_EQ a e) as [[|]|] eqn:Hd.
  - pose proof (decide_branch_sound SEGS E M k BC_EQ a e true HK Hd) as Heq. cbn [branch_taken] in Heq. apply bv_eqb_eq in Heq. exact Heq.
  - destruct (erange k (mkAlu ALU_SUB a e)) as [[lo hi]|] eqn:Hr; [|discriminate].
    apply andb_prop in H as [H0 H1]. apply Z.eqb_eq in H0. apply Z.eqb_eq in H1. subst lo hi.
    pose proof (erange_sound SEGS E M k _ 0 0 HK Hr) as Hb. rewrite mkAlu_denot in Hb.
    cbn [alu64 alu] in Hb. rewrite bv_sub_unsigned in Hb. unfold bv_wrap in Hb.
    pose proof (u64_range (edenot E a)) as Ra. pose proof (u64_range (edenot E e)) as Re.
    apply bv_eq. change (bv_modulus 64) with (2 ^ 64)%Z in Hb. unfold two64 in *.
    assert (Hm : ((bv_unsigned (edenot E a) - bv_unsigned (edenot E e)) mod 2 ^ 64 = 0)%Z) by lia.
    apply Z.mod_divide in Hm; [|lia]. destruct Hm as [q Hq]. assert (q = 0)%Z by nia. subst q. lia.
  - destruct (erange k (mkAlu ALU_SUB a e)) as [[lo hi]|] eqn:Hr; [|discriminate].
    apply andb_prop in H as [H0 H1]. apply Z.eqb_eq in H0. apply Z.eqb_eq in H1. subst lo hi.
    pose proof (erange_sound SEGS E M k _ 0 0 HK Hr) as Hb. rewrite mkAlu_denot in Hb.
    cbn [alu64 alu] in Hb. rewrite bv_sub_unsigned in Hb. unfold bv_wrap in Hb.
    pose proof (u64_range (edenot E a)) as Ra. pose proof (u64_range (edenot E e)) as Re.
    apply bv_eq. change (bv_modulus 64) with (2 ^ 64)%Z in Hb. unfold two64 in *.
    assert (Hm : ((bv_unsigned (edenot E a) - bv_unsigned (edenot E e)) mod 2 ^ 64 = 0)%Z) by lia.
    apply Z.mod_divide in Hm; [|lia]. destruct Hm as [q Hq]. assert (q = 0)%Z by nia. subst q. lia.
Qed.
Lemma respell_sound : forall E cs R FULL model r e cs',
  cs_ok E cs R FULL model -> node_respell cs r e = Some cs' -> cs_ok E cs' R FULL model /\ pc cs' = pc cs.
Proof using .
  intros E cs R FULL model r e cs' HC H. unfold node_respell in H.
  destruct (Nat.ltb 0 r && Nat.ltb r 32 && AP.expr_vars_lt (nxt cs) e && respell_ok (kn cs) (reg cs r) e)%bool eqn:Hc; [|discriminate].
  injection H as <-.
  apply andb_prop in Hc as [Hc Hok]. apply andb_prop in Hc as [Hc _]. apply andb_prop in Hc as [H1 H2]. apply Nat.ltb_lt in H1. apply Nat.ltb_lt in H2.
  pose proof (respell_ok_sound E _ (kn cs) (reg cs r) e (co_know _ _ _ _ _ HC) Hok) as Heq.
  split; [|reflexivity].
  destruct HC; constructor; cbn [set_reg with_ss a_ss mk_ss s_regs s_log s_know kn a_maps a_totsz a_ylo a_eager a_vis a_abytes a_brk a_fd a_tidset]; try assumption; try reflexivity.
  apply regs_ok_respell; [assumption | lia | unfold reg in Heq; symmetry; exact Heq].
Qed.

Definition LCOK (lc : option loopctx) (D : TSet) (E : env) (fs : Fs.Fs) : Prop :=
  match lc with
  | None => True
  | Some (LC h nx lo hi) => ((nx0 <= lo)%nat /\ (lo <= hi)%nat /\ length (s_regs (a_ss nx)) = 32%nat) /\
              forall E' R' F' m', env_agree lo E E' -> cs_ok E' nx R' F' m' -> m_fs m' = fs ->
                srealizes SEGSr (cfg R' h F' m') D

  | Some (JC j js sk b lo) => ((nx0 <= b)%nat /\ (b <= lo)%nat /\ length (s_regs (a_ss js)) = 32%nat) /\
              forall E' R' F' m', env_agree b E E' -> cs_ok E' js R' F' m' -> m_fs m' = fs ->
                srealizes SEGSr (cfg R' (pc js) F' m') (sd D E' fs sk)
  end.

Lemma LCOK_bnd : forall lc D E fs, LCOK lc D E fs -> (nx0 <= match lc with Some c => lc_bnd c | None => nx0 end)%nat.
Proof using . intros [[h nx lo hi|j js sk b lo]|] D E fs HL; cbn [LCOK lc_bnd] in *; [destruct HL as [(H1 & H2 & _) _]; lia | destruct HL as [(H1 & _ & _) _]; lia | lia]. Qed.

Definition lc_guard (lc : option loopctx) (cs : acs) : bool :=
  match lc with Some c => Nat.leb (lc_bnd c) (nxt cs) | None => true end.

Lemma LCOK_agree : forall lc D E E' fs cs,
  LCOK lc D E fs -> lc_guard lc cs = true -> env_agree (nxt cs) E E' -> LCOK lc D E' fs.
Proof using .
  intros [[h nx lo hi|j js sk b lo]|] D E E' fs cs HL Hg Hag; [| |exact I]; cbn [LCOK lc_guard lc_bnd] in *;
  apply Nat.leb_le in Hg; destruct HL as [(Hn0 & Hlh & Hlen) HL]; (split; [split; [exact Hn0 | split; [exact Hlh | exact Hlen]]|]);
  intros E2 R' F' m' Hag2; apply HL; (eapply env_agree_trans; [eapply env_agree_le; [exact Hag | lia] | exact Hag2]).
Qed.

Lemma LCOK_agree_gb : forall lc D E E' fs,
  LCOK lc D E fs -> env_agree (match lc with Some c => lc_bnd c | None => nx0 end) E E' -> LCOK lc D E' fs.
Proof using .
  intros [[h nx lo hi|j js sk b lo]|] D E E' fs HL Hag; [| |exact I]; cbn [LCOK lc_bnd] in *;
  destruct HL as [(Hn0 & Hlh & Hlen) HL]; (split; [split; [exact Hn0 | split; [exact Hlh | exact Hlen]]|]);
  intros E2 R' F' m' Hag2; apply HL; (eapply env_agree_trans; [eapply env_agree_le; [exact Hag | lia] | exact Hag2]).
Qed.

Lemma cont_agree : forall bfuel fuel lc k cs cs' s E model D,
  CHECK bfuel fuel lc cs' k = COk s ->
  LCOK lc D E (m_fs model) -> lc_guard lc cs = true -> D [] ->
  (forall E R FULL model, cs_ok E cs' R FULL model -> LCOK lc D E (m_fs model) -> D [] ->
     srealizes SEGSr (cfg R (pc cs') FULL model) (sd D E (m_fs model) s)) ->
  forall E' R' FULL' model',
    env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> cs_ok E' cs' R' FULL' model' -> m_fs model' = m_fs model ->
    srealizes SEGSr (cfg R' (pc cs') FULL' model') (sd D E (m_fs model) s).
Proof using HOLES_agree.
  intros bfuel fuel lc k cs cs' s E model D Hc HL Hg HD IH E' R' FULL' model' [Hag Hag2] HC' Hfs.
  rewrite (sd_agree D E E' (m_fs model) s Hag (check_vars _ _ _ _ _ _ Hc)), <- Hfs.
  apply (IH E' R' FULL' model' HC'); [|exact HD]. rewrite Hfs. eapply LCOK_agree; [exact HL | exact Hg | exact Hag2].
Qed.

Theorem check_sound : forall fuel bfuel lc p cs s,
  CHECK bfuel fuel lc cs p = COk s ->
  forall E R FULL model D, cs_ok E cs R FULL model -> LCOK lc D E (m_fs model) -> D [] ->
  srealizes SEGSr (cfg R (pc cs) FULL model) (sd D E (m_fs model) s).
Proof using HOLES_agree HOLES_nil HS_sound HULL_ok IT_ok SEGS_in_hull SEGS_wx VSEGS_nx SHADOW_ok SINV_agree SINV_frame argH_agree argH_high node_brk2_sound node_brk2s_sound node_emit_sound node_exit_sound node_ext2_sound node_ext_sound node_join_sound node_mmap2_sound node_mmapin_sound node_mprotect2_sound node_sys_sound node_x_sound.
  induction fuel as [|fuel IH]; intros bfuel lc p cs s Hc E R FULL model D HC HL HD; [discriminate|].
  cbn [AP.check] in Hc.
  match type of Hc with (if negb ?g then _ else _) = _ => destruct g eqn:Hg; [|discriminate] end. cbn [negb] in Hc.
  assert (CONT : forall k cs' s', CHECK bfuel fuel lc cs' k = COk s' ->
            forall E' R' FULL' model', env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> cs_ok E' cs' R' FULL' model' ->
            m_fs model' = m_fs model -> srealizes SEGSr (cfg R' (pc cs') FULL' model') (sd D E (m_fs model) s')).
  { intros k cs' s' Hk. eapply cont_agree; [exact Hk | exact HL | exact Hg | exact HD | intros; eapply IH; eassumption]. }
  assert (SAME : forall k cs' s', CHECK bfuel fuel lc cs' k = COk s' -> cs_ok E cs' R FULL model ->
            srealizes SEGSr (cfg R (pc cs') FULL model) (sd D E (m_fs model) s')).
  { intros k cs' s' Hk HC'. refine (CONT k cs' s' Hk E R FULL model (conj (env_agree_refl _ _) (env_agree_refl _ _)) HC' eq_refl). }
  destruct p as [stops k|e mid k1 k2|ce cmid ck1 ck2|db1 db2 dk1 dk2|sb1 sn1 sb2 sn2 k| |K k|jb joff jn k|ixs k|db dn k|gws k|bm k|hrs k|hbK k|r logc fb k|y k|ma mb|ia ib ic|qa qb|ka kb|x args k|xid xargs k|eid eargs k|bid bargs kb1 kb2|lJ lN linv lbody lk| |h| | |fi fsz fk|gi gsz gk|gb gn gk2|ub un uk|hlo hhi hk|ilo ihi ik|djp drs dk|rnm rnk|cpk|vj vjs vlo vka vk|mj|ab an ak|hws hwk|rsr rse rsk|iha ihb ihc|hcb hcn hck|bka bkb|cjb1 cjb2 cjp cjrs cjk|far fak|vsb vsn vsk|kjb1 kjo1 kjn1 kjb2 kjo2 kjn2 kjk|iww iwfs iwk].
  -
    destruct (run_block_gc SEGS IT _ KC bfuel (stops ++ STOPS A) cs) as [cs1|] eqn:Hrb; [|discriminate].
    pose proof (LCOK_bnd lc D E (m_fs model) HL) as Hgb.
    eapply run_block_gc_sound; [exact Hgb | exact Hrb | exact HC |].
    intros E' R' FULL' model' Hag HC1 Hfs. exact (CONT k cs1 s Hc E' R' FULL' model' Hag HC1 Hfs).
  -
    destruct (AP.expr_vars_lt nx0 e) eqn:Hv; [|discriminate].
    destruct (crange (kn cs) e) as [[lo hi]|] eqn:Hr; [|discriminate].
    destruct (Z.leb lo mid && Z.ltb mid hi)%bool.
    2: {
         pose proof (crange_sound E _ (kn cs) e lo hi (co_know _ _ _ _ _ HC) Hr) as Hb.
         destruct (Z.leb_spec hi mid) as [Hle|Hgt]; [exact (SAME k1 _ s Hc HC) | exact (SAME k2 _ s Hc HC)]. }
    destruct (CHECK bfuel fuel lc (set_kn cs (KRange e lo mid :: kn cs)) k1) as [s1|] eqn:H1; [|discriminate].
    destruct (CHECK bfuel fuel lc (set_kn cs (KRange e (mid+1) hi :: kn cs)) k2) as [s2|] eqn:H2; [|discriminate].
    injection Hc as <-. cbn [sd].
    destruct (split_sound_c cs e mid lo hi E R FULL model HC Hr) as [HCl HCr].
    destruct (Z.leb_spec (bv_unsigned (edenot E e)) mid) as [Hle|Hgt].
    + exact (SAME k1 _ s1 H1 (HCl Hle)).
    + exact (SAME k2 _ s2 H2 (HCr ltac:(lia))).
  -
    destruct (crange (kn cs) ce) as [[lo hi]|] eqn:Hr; [|discriminate].
    destruct (Z.leb lo cmid && Z.ltb cmid hi)%bool.
    2: { cbn [negb] in Hc. destruct (Z.leb hi cmid); [exact (SAME ck1 _ s Hc HC) | exact (SAME ck2 _ s Hc HC)]. }
    cbn [negb] in Hc. cbv zeta in Hc.
    destruct (split_sound_c cs ce cmid lo hi E R FULL model HC Hr) as [HCl HCr].
    destruct (kn_contra (kn (set_kn cs (KRange ce lo cmid :: kn cs)))) eqn:Hk1.
    { destruct (Z.leb_spec (bv_unsigned (edenot E ce)) cmid) as [Hle|Hgt].
      - exfalso. exact (kn_contra_sound E _ _ (co_know _ _ _ _ _ (HCl Hle)) Hk1).
      - exact (SAME ck2 _ s Hc (HCr ltac:(lia))). }
    destruct (kn_contra (kn (set_kn cs (KRange ce (cmid + 1) hi :: kn cs)))) eqn:Hk2.
    { destruct (Z.leb_spec (bv_unsigned (edenot E ce)) cmid) as [Hle|Hgt].
      - exact (SAME ck1 _ s Hc (HCl Hle)).
      - exfalso. exact (kn_contra_sound E _ _ (co_know _ _ _ _ _ (HCr ltac:(lia))) Hk2). }
    destruct (CHECK bfuel fuel lc (set_kn cs (KRange ce lo cmid :: kn cs)) ck1) as [s1|] eqn:H1; [|discriminate].
    destruct (CHECK bfuel fuel lc (set_kn cs (KRange ce (cmid+1) hi :: kn cs)) ck2) as [s2|] eqn:H2; [|discriminate].
    destruct (shape_eqb s1 s2) eqn:Hse; [|discriminate]. injection Hc as <-. apply shape_eqb_eq in Hse. subst s2.
    destruct (Z.leb_spec (bv_unsigned (edenot E ce)) cmid) as [Hle|Hgt].
    + exact (SAME ck1 _ s1 H1 (HCl Hle)).
    + exact (SAME ck2 _ s1 H2 (HCr ltac:(lia))).
  -
    destruct (node_casedisj cs db1 db2) as [[csa csb]|] eqn:Hn; [|discriminate].
    destruct (CHECK bfuel fuel lc csa dk1) as [s1|] eqn:H1; [|discriminate].
    destruct (CHECK bfuel fuel lc csb dk2) as [s2|] eqn:H2; [|discriminate].
    destruct (shape_eqb s1 s2) eqn:Hse; [|discriminate]. injection Hc as <-. apply shape_eqb_eq in Hse. subst s2.
    destruct (casedisj_sound cs db1 db2 csa csb E R FULL model HC Hn) as [[HC' Hpc]|[HC' Hpc]]; rewrite <- Hpc.
    + exact (SAME dk1 _ s1 H1 HC').
    + exact (SAME dk2 _ s1 H2 HC').
  -
    destruct (node_shdisj A cs sb1 sn1 sb2 sn2) as [cs1|] eqn:Hn; [|discriminate].
    destruct (shdisj_sound cs sb1 sn1 sb2 sn2 cs1 E R FULL model HC Hn) as [HC' Hpc]. rewrite <- Hpc.
    exact (SAME k _ s Hc HC').
  -
    destruct (kn_contra (kn cs)) eqn:Hk; [|discriminate]. exfalso.
    exact (kn_contra_sound E _ (kn cs) (co_know _ _ _ _ _ HC) Hk).
  -
    destruct (fact_ok (kn cs) K) eqn:Hf; [|discriminate].
    exact (SAME k _ s Hc (fact_sound E cs R FULL model K HC Hf)).
  -
    destruct (node_join SEGS cs jb joff jn) as [cs1|] eqn:Hn; [|discriminate].
    eapply (node_join_sound jb joff jn cs cs1 E R FULL model); [exact HC | reflexivity | exact Hn |]. exact (CONT k cs1 s Hc).
  -
    exact (SAME k _ s Hc (forget_sound E cs R FULL model ixs HC)).
  -
    assert (Hpc : pc (node_droprange cs db dn) = pc cs) by (unfold node_droprange; destruct (split_lit db); reflexivity).
    rewrite <- Hpc. exact (SAME k _ s Hc (droprange_sound E cs R FULL model db dn HC)).
  -
    rewrite <- (pc_set_kn cs (kn_keep (kn cs) gws)).
    exact (SAME k _ s Hc (cs_ok_set_kn E cs R FULL model _ HC (know_ok_filter E _ _ (kn cs) (co_know _ _ _ _ _ HC)))).
  -
    destruct (node_bump cs bm) as [cs1|] eqn:Hn; [|discriminate].
    destruct (bump_sound E cs R FULL model bm cs1 HC Hn) as [HC1 Hpc]. rewrite <- Hpc.
    exact (SAME k _ s Hc HC1).
  -
    destruct (node_havoc nx0 cs hrs) as [cs1|] eqn:Hn; [|discriminate].
    destruct (havoc_sound E cs R FULL model hrs cs1 HC Hn) as (E' & Hag & HC1 & Hpc). rewrite <- Hpc.
    exact (CONT k cs1 s Hc E' R FULL model Hag HC1 eq_refl).
  -
    destruct (node_havocbig nx0 cs hbK) as [cs1|] eqn:Hn; [|discriminate].
    destruct (havocbig_sound E cs R FULL model hbK cs1 HC Hn) as (E' & Hag & HC1 & Hpc). rewrite <- Hpc.
    exact (CONT k cs1 s Hc E' R FULL model Hag HC1 eq_refl).
  -
    destruct (node_fresh nx0 cs r logc fb) as [cs1|] eqn:Hn; [|discriminate].
    eapply (node_fresh_sound_pf r logc fb cs cs1 E R FULL model); [exact HC | reflexivity | exact Hn |]. exact (CONT k cs1 s Hc).
  -
    destruct (is_ecall_at SEGS cs) eqn:Hec; [|discriminate].
    destruct (node_sys A nx0 y cs) as [cs1|] eqn:Hn; [|discriminate].
    eapply (node_sys_sound y cs cs1 E R FULL model); [exact HC | exact Hec | exact Hn |]. exact (CONT k cs1 s Hc).
  -
    destruct (is_ecall_at SEGS cs) eqn:Hec; [|discriminate].
    destruct (node_mmap2 A nx0 LIMIT cs) as [[csa csb]|] eqn:Hn; [|discriminate].
    eapply (node_mmap2_sound cs csa csb E R FULL model); [exact HC | exact Hec | exact Hn | exact (CONT mb csb s Hc)].
  -
    destruct (is_ecall_at SEGS cs) eqn:Hec; [|discriminate].
    destruct (node_mmapin A LIMIT false cs) as [[[csa csb] cscs]|] eqn:Hn; [|discriminate].
    eapply (node_mmapin_sound false cs csa csb cscs E R FULL model); [exact HC | exact Hec | exact Hn | exact (CONT ib csb s Hc)].
  -
    destruct (is_ecall_at SEGS cs) eqn:Hec; [|discriminate].
    destruct (node_mprotect2 A LIMIT cs) as [[csa csb]|] eqn:Hn; [|discriminate].
    eapply (node_mprotect2_sound cs csa csb E R FULL model); [exact HC | exact Hec | exact Hn | exact (CONT qb csb s Hc)].
  -
    destruct (is_ecall_at SEGS cs) eqn:Hec; [|discriminate].
    destruct (node_brk2 A LIMIT cs) as [[csa csb]|] eqn:Hn; [|discriminate].
    destruct (CHECK bfuel fuel lc csa ka) as [sa|] eqn:H1; [|discriminate].
    destruct (CHECK bfuel fuel lc csb kb) as [sb|] eqn:H2; [|discriminate].
    destruct (shape_eqb sa sb) eqn:Hse; [|discriminate]. injection Hc as <-. apply shape_eqb_eq in Hse. subst sb.
    eapply (node_brk2_sound cs csa csb E R FULL model); [exact HC | exact Hec | exact Hn | exact (CONT ka csa sa H1) | exact (CONT kb csb sa H2)].
  -
    destruct (node_x SEGS A nx0 rz x args cs) as [cs1|] eqn:Hn; [|discriminate].
    eapply (node_x_sound x args cs cs1 E R FULL model); [exact HC | reflexivity | exact Hn |]. exact (CONT k cs1 s Hc).
  -
    destruct (XN xid xargs cs) as [cs1|] eqn:Hn; [|discriminate].
    eapply (node_ext_sound xid xargs cs cs1 E R FULL model); [exact HC | reflexivity | exact Hn |]. exact (CONT k cs1 s Hc).
  -
    destruct (XE eid eargs cs) as [[[fd ps] cs1]|] eqn:Hn; [|discriminate].
    destruct (CHECK bfuel fuel lc cs1 k) as [s1|] eqn:H1; [|discriminate]. injection Hc as <-. cbn [sd].
    eapply (node_emit_sound eid eargs cs fd ps cs1 E R FULL model); [exact HC | exact Hn | apply sd_has_nil; exact HD |]. exact (CONT k cs1 s1 H1).
  -
    destruct (XB bid bargs cs) as [[csa csb]|] eqn:Hn; [|discriminate].
    destruct (CHECK bfuel fuel lc csa kb1) as [sa|] eqn:H1; [|discriminate].
    destruct (CHECK bfuel fuel lc csb kb2) as [sb|] eqn:H2; [|discriminate].
    injection Hc as <-. cbn [sd].
    eapply (node_ext2_sound bid bargs cs csa csb E R FULL model); [exact HC | exact Hn | exact (CONT kb1 csa sa H1) | exact (CONT kb2 csb sb H2)].
  -
    destruct (loop_ok nx0 cs lJ lN linv) as [nhi|] eqn:Hlo; [|discriminate].
    destruct (Z.eqb (pc linv) (pc cs) && entails_h A (Datatypes.S lJ) (nxt linv) cs (inst linv lJ (ELit 0)))%bool eqn:Ht; [|discriminate].
    apply andb_prop in Ht as [Hpc Hent]. apply Z.eqb_eq in Hpc.
    destruct (CHECK bfuel fuel (Some (LC (pc cs) (inst linv lJ (eaddz (EVar lJ) 1)) (Datatypes.S lJ) (nxt linv))) (loop_body_state lJ lN nhi linv) lbody) as [sb|] eqn:Hbody; [|discriminate].
    destruct sb; try discriminate. rename Hc into Hk.
    destruct (loop_ok_facts cs lJ lN linv nhi Hlo) as (Ffr & FJ & FJh & Flog & Flen & FvN & FxN & Fnhi).
    destruct (fresh_ok_parts cs Ffr) as (_ & _ & _ & _ & _ & _ & Fle).
    pose proof (xhi_sound SEGS E _ (kn cs) lN nhi (co_know _ _ _ _ _ HC) FxN) as HNv.
    set (Nv := bv_unsigned (edenot E lN)) in *. pose proof (u64_range (edenot E lN)) as RN. fold Nv in RN.
    set (D0 := sd D E (m_fs model) s).
    assert (HD0 : D0 []) by (apply sd_has_nil; exact HD).
    set (h := pc cs) in *.

    assert (Q : forall m j E' R' F' m', j = Nv - Z.of_nat m -> 0 <= j -> env_agree (nxt cs) E E' ->
               cs_ok E' (inst linv lJ (ELit j)) R' F' m' -> m_fs m' = m_fs model ->
               srealizes SEGSr (cfg R' h F' m') D0).
    { induction m as [|m IHm]; intros j E' R' F' m' Hj Hj0 Hag HCj Hfs.
      -
        assert (HNe : edenot E' lN = edenot E' (ELit j)).
        { cbn [edenot]. rewrite <- (edenot_agree' (nxt cs) E E' lN Hag FvN). apply bv_eq. rewrite u_small by lia. cbn in Hj. lia. }
        assert (HCN : cs_ok E' (inst linv lJ lN) R' F' m').
        { apply (proj2 (cs_ok_inst E' lJ lN linv R' F' m' ltac:(lia) Flog)). rewrite HNe.
          apply (proj1 (cs_ok_inst E' lJ (ELit j) linv R' F' m' ltac:(lia) Flog)). exact HCj. }
        unfold D0. rewrite (sd_agree D E E' (m_fs model) s ltac:(eapply env_agree_le; [exact Hag | exact Fle]) (check_vars _ _ _ _ _ _ Hk)).
        rewrite <- Hfs. replace h with (pc (inst linv lJ lN)) by (unfold h; rewrite pc_inst; exact Hpc).
        apply (IH bfuel lc lk _ s Hk E' R' F' m' D HCN); [|exact HD].
        rewrite Hfs. eapply LCOK_agree; [exact HL | exact Hg | exact Hag].
      -
        set (E'' := upd E' lJ (Z_to_bv 64 j)).
        assert (Hjlt : j < Nv) by lia.
        assert (HCinv : cs_ok E'' linv R' F' m').
        { unfold E''. replace (Z_to_bv 64 j) with (edenot E' (ELit j)) by reflexivity.
          apply (proj1 (cs_ok_inst E' lJ (ELit j) linv R' F' m' ltac:(lia) Flog)). exact HCj. }
        assert (Hag'' : env_agree (nxt cs) E E'').
        { eapply env_agree_trans; [exact Hag|]. eapply env_agree_le; [apply upd_agree | exact FJ]. }
        assert (HNE'' : edenot E'' lN = edenot E lN) by (symmetry; eapply (edenot_agree' (nxt cs)); [exact Hag'' | exact FvN]).
        assert (HJ'' : ev E'' lJ = Z_to_bv 64 j) by (unfold E''; apply upd_at).
        assert (HCb : cs_ok E'' (loop_body_state lJ lN nhi linv) R' F' m').
        { unfold loop_body_state, add_kn. apply cs_ok_set_kn; [exact HCinv|]. apply Forall_app. split; [|exact (co_know _ _ _ _ _ HCinv)].
          constructor; [|constructor; [|constructor]]; cbn [kentry_ok edenot].
          - rewrite HJ'', u_small by lia. lia.
          - unfold esub. rewrite mkAlu_denot, u_sub64. cbn [edenot]. rewrite HNE'', HJ''. fold Nv. rewrite u_small by lia.
            rewrite Z.mod_small by lia. lia. }
        replace h with (pc (loop_body_state lJ lN nhi linv)) by exact Hpc.
        refine (IH bfuel _ lbody _ SNext Hbody E'' R' F' m' D0 HCb _ HD0).

        cbn [LCOK]. split.
        { split; [lia|]. split; [lia|]. unfold inst. cbn [a_ss s_regs mk_ss]. rewrite length_map. exact Flen. }
        intros E3 R3 F3 m3 Hag3 HC3 Hfs3.
        assert (HJ3 : ev E3 lJ = Z_to_bv 64 j) by (rewrite <- HJ''; symmetry; apply (proj1 Hag3); lia).
        assert (Hnext : edenot E3 (eaddz (EVar lJ) 1) = Z_to_bv 64 (j + 1)).
        { unfold eaddz. rewrite mkAlu_denot. cbn [edenot]. rewrite HJ3. apply bv_eq. rewrite u_add64, !u_small by lia. rewrite Z.mod_small by lia. reflexivity. }
        set (E4 := upd E3 lJ (Z_to_bv 64 (j + 1))).
        apply (IHm (j + 1) E4 R3 F3 m3); [lia | lia | | | rewrite Hfs3; exact Hfs].
        + eapply env_agree_trans; [exact Hag''|]. eapply env_agree_trans; [eapply env_agree_le; [exact Hag3 | lia]|].
          eapply env_agree_le; [apply upd_agree | exact FJ].
        + apply (proj2 (cs_ok_inst E4 lJ (ELit (j + 1)) linv R3 F3 m3 ltac:(lia) Flog)).
          unfold E4. cbn [edenot]. rewrite upd_upd. rewrite <- Hnext.
          apply (proj1 (cs_ok_inst E3 lJ (eaddz (EVar lJ) 1) linv R3 F3 m3 ltac:(lia) Flog)). exact HC3. }

    destruct (entails_h_sound (Datatypes.S lJ) (nxt linv) E cs (inst linv lJ (ELit 0)) R FULL model HC Hent ltac:(lia)
                ltac:(unfold inst; cbn [a_ss s_regs mk_ss]; rewrite length_map; exact Flen)) as (E1 & Hag1 & _ & HC1 & _).
    unfold D0 in Q. apply (Q (Z.to_nat Nv) 0 E1 R FULL model); [lia | lia | eapply env_agree_le; [exact Hag1 | lia] | exact HC1 | reflexivity].
  -
    destruct lc as [[h nx lo hi|j' js' sk' b' lo']|]; [|discriminate|discriminate].
    destruct (Z.eqb (pc cs) h && entails_h A lo hi cs nx)%bool eqn:Ht; [|discriminate]. injection Hc as <-. cbn [sd].
    apply andb_prop in Ht as [Hpc Hent]. apply Z.eqb_eq in Hpc.
    cbn [LCOK] in HL. destruct HL as [(Hn0 & Hlh & Hlen) HL]. cbn [lc_guard lc_bnd] in Hg. apply Nat.leb_le in Hg.
    destruct (entails_h_sound lo hi E cs nx R FULL model HC Hent Hn0 Hlen) as (E' & Hag & _ & HC' & Hpc').
    rewrite Hpc. exact (HL E' R FULL model Hag HC' eq_refl).
  -
    destruct (HS h) as [ch|] eqn:Hh; [|discriminate].
    destruct (entails cs ch) eqn:He; [|discriminate]. injection Hc as <-. cbn [sd].
    destruct (entails_sound E cs ch R FULL model HC He) as [HC' Hpc].
    rewrite <- Hpc. exact (HS_sound h ch Hh E R FULL model HC').
  -
    destruct (is_ecall_at SEGS cs) eqn:Hec; [|discriminate].
    destruct (node_exit cs) as [code|] eqn:Hn; [|discriminate]. injection Hc as <-. cbn [sd].
    eapply node_exit_sound; eassumption.
  -
    discriminate.
  -
    destruct (node_fog cs fi fsz) as [cs1|] eqn:Hn; [|discriminate].
    destruct (fog_sound E cs R FULL model fi fsz cs1 HC Hn) as [HC1 Hpc]. rewrite <- Hpc. exact (SAME fk _ s Hc HC1).
  -
    destruct (node_fognew cs gi gsz) as [cs1|] eqn:Hn; [|discriminate].
    destruct (fognew_sound E cs R FULL model gi gsz cs1 HC Hn) as [HC1 Hpc]. rewrite <- Hpc. exact (SAME gk _ s Hc HC1).
  -
    destruct (node_ghost LIMIT cs gb gn) as [cs1|] eqn:Hn; [|discriminate].
    destruct (ghost_sound E cs R FULL model gb gn cs1 HC Hn) as [HC1 Hpc]. rewrite <- Hpc. exact (SAME gk2 _ s Hc HC1).
  -
    destruct (node_unvis A cs ub un) as [cs1|] eqn:Hn; [|discriminate].
    destruct (unvis_sound E cs R FULL model ub un cs1 HC Hn) as [HC1 Hpc]. rewrite <- Hpc. exact (SAME uk _ s Hc HC1).
  -
    destruct (node_havocbrk nx0 cs hlo hhi) as [cs1|] eqn:Hn; [|discriminate].
    destruct (havocbrk_sound E cs R FULL model hlo hhi cs1 HC Hn) as (E' & Hag & HC1 & Hpc). rewrite <- Hpc.
    exact (CONT hk cs1 s Hc E' R FULL model Hag HC1 eq_refl).
  -
    destruct (node_intro nx0 cs ilo ihi) as [cs1|] eqn:Hn; [|discriminate].
    destruct (intro_sound E cs R FULL model ilo ihi cs1 HC Hn) as (E' & Hag & HC1 & Hpc). rewrite <- Hpc.
    exact (CONT ik cs1 s Hc E' R FULL model Hag HC1 eq_refl).
  -
    destruct (branch_probe IT cs) as [e|] eqn:Hbp; [|discriminate].
    destruct (crange (kn cs) e) as [[lo hi]|] eqn:Hr; [|discriminate].
    pose proof (LCOK_bnd lc D E (m_fs model) HL) as Hgb.
    destruct (Z.ltb hi 1 || Z.ltb 0 lo)%bool eqn:Hdec.
    {
      destruct (run_block_gc SEGS IT _ KC bfuel (djp :: STOPS A) cs) as [cs1|] eqn:Hrb; [|discriminate].
      destruct (Z.eqb (pc cs1) djp); [|discriminate].
      eapply run_block_gc_sound; [exact Hgb | exact Hrb | exact HC |].
      intros E' R' FULL' model' Hag HC1 Hfs. exact (CONT dk cs1 s Hc E' R' FULL' model' Hag HC1 Hfs). }
    cbv zeta in Hc.
    destruct (run_block_gc SEGS IT _ KC bfuel (djp :: STOPS A) (set_kn cs (KRange e lo 0 :: kn cs))) as [ca|] eqn:Hra; [|discriminate].
    destruct (run_block_gc SEGS IT _ KC bfuel (djp :: STOPS A) (set_kn cs (KRange e 1 hi :: kn cs))) as [cb|] eqn:Hrb; [|discriminate].
    destruct (node_diamond_join A nx0 (nxt cs) djp drs ca cb) as [csj|] eqn:Hj; [|discriminate].
    destruct (split_sound_c cs e 0 lo hi E R FULL model HC Hr) as [HCl HCr].
    destruct (diamond_join_sound (nxt cs) djp drs ca cb csj Hj) as [Ja Jb].
    destruct (Z.leb_spec (bv_unsigned (edenot E e)) 0) as [Hle|Hgt].
    + rewrite <- (pc_set_kn cs (KRange e lo 0 :: kn cs)).
      eapply run_block_gc_sound; [exact Hgb | exact Hra | exact (HCl Hle) |].
      intros E' R' FULL' model' [Hag0 Hag1] HC1 Hfs.
      destruct (Ja E' R' FULL' model' HC1) as (E'' & [Hag2a Hag2b] & HC2 & Hpc2). rewrite <- Hpc2.
      change (env_agree (nxt cs) E E') in Hag1.
      exact (CONT dk csj s Hc E'' R' FULL' model'
               (conj (env_agree_trans _ _ _ _ Hag0 Hag2a) (env_agree_trans _ _ _ _ Hag1 Hag2b)) HC2 Hfs).
    + rewrite <- (pc_set_kn cs (KRange e 1 hi :: kn cs)).
      eapply run_block_gc_sound; [exact Hgb | exact Hrb | exact (HCr ltac:(lia)) |].
      intros E' R' FULL' model' [Hag0 Hag1] HC1 Hfs.
      destruct (Jb E' R' FULL' model' HC1) as (E'' & [Hag2a Hag2b] & HC2 & Hpc2). rewrite <- Hpc2.
      change (env_agree (nxt cs) E E') in Hag1.
      exact (CONT dk csj s Hc E'' R' FULL' model'
               (conj (env_agree_trans _ _ _ _ Hag0 Hag2a) (env_agree_trans _ _ _ _ Hag1 Hag2b)) HC2 Hfs).
  -
    destruct (node_rename _ cs rnm) as [cs1|] eqn:Hn; [|discriminate].
    pose proof (LCOK_bnd lc D E (m_fs model) HL) as Hgb.
    destruct (rename_sound _ E cs R FULL model rnm cs1 Hgb HC Hn) as (E' & Hag & HC1 & Hpc). rewrite <- Hpc.
    rewrite (sd_agree D E E' (m_fs model) s (env_agree_le _ _ _ _ Hag Hgb) (check_vars _ _ _ _ _ _ Hc)).
    eapply IH; [exact Hc | exact HC1 | eapply LCOK_agree_gb; [exact HL | exact Hag] | exact HD].
  -
    destruct (node_compact _ cs) as [cs1|] eqn:Hn; [|discriminate].
    pose proof (LCOK_bnd lc D E (m_fs model) HL) as Hgb.
    destruct (compact_sound _ E cs R FULL model cs1 Hgb HC Hn) as (E' & Hag & HC1 & Hpc). rewrite <- Hpc.
    rewrite (sd_agree D E E' (m_fs model) s (env_agree_le _ _ _ _ Hag Hgb) (check_vars _ _ _ _ _ _ Hc)).
    eapply IH; [exact Hc | exact HC1 | eapply LCOK_agree_gb; [exact HL | exact Hag] | exact HD].
  -
    destruct (via_ok nx0 cs vjs vlo) eqn:Hv; [|discriminate].
    destruct (CHECK bfuel fuel lc vjs vk) as [sk|] eqn:Hk; [|discriminate].
    unfold via_ok in Hv. repeat match type of Hv with (_ && _)%bool = true => apply andb_prop in Hv as [Hv ?X] end.
    match goal with Hl : match s_log (a_ss vjs) with _ => _ end = true |- _ => clear Hl end.
    match goal with Hl : Nat.eqb (length _) 32 = true |- _ => apply Nat.eqb_eq in Hl; rename Hl into Hlen end.
    repeat match goal with Hl : Nat.leb _ _ = true |- _ => apply Nat.leb_le in Hl end.
    pose proof (LCOK_bnd lc D E (m_fs model) HL) as Hgb.
    assert (Hgb' : (match lc with Some c => lc_bnd c | None => nx0 end <= nxt cs)%nat).
    { destruct lc as [c|]; [apply Nat.leb_le; exact Hg | lia]. }
    apply (IH bfuel (Some (JC vj vjs sk (nxt cs) vlo)) vka cs s Hc E R FULL model D HC); [|exact HD].
    cbn [LCOK]. split; [split; [lia | split; [lia | exact Hlen]]|].
    intros E' R' F' m' Hag HC' Hfs. rewrite <- Hfs.
    apply (IH bfuel lc vk vjs sk Hk E' R' F' m' D HC'); [|exact HD].
    rewrite Hfs. eapply LCOK_agree_gb; [exact HL|]. eapply env_agree_le; [exact Hag | exact Hgb'].
  -
    destruct lc as [[h nx lo hi|j' js' sk' b' lo']|]; [discriminate| |discriminate].
    destruct (Nat.eqb mj j' && Z.eqb (pc cs) (pc js') && shape_vars_lt nx0 sk' && entails_h A lo' (nxt js') cs js')%bool eqn:Ht; [|discriminate].
    injection Hc as <-.
    apply andb_prop in Ht as [Ht Hent]. apply andb_prop in Ht as [Ht Hsv]. apply andb_prop in Ht as [_ Hpc]. apply Z.eqb_eq in Hpc.
    cbn [LCOK] in HL. destruct HL as [(Hn0 & Hbl & Hlen) HJ].
    destruct (entails_h_sound lo' (nxt js') E cs js' R FULL model HC Hent ltac:(clear -Hn0 Hbl; lia) Hlen) as (E' & Hag & _ & HC' & Hpc').
    assert (Hn0l : (nx0 <= lo')%nat) by lia.
    rewrite (sd_agree D E E' (m_fs model) sk' (env_agree_le nx0 lo' E E' Hag Hn0l) Hsv). rewrite Hpc.
    exact (HJ E' R FULL model (env_agree_le _ _ _ _ Hag Hbl) HC' eq_refl).
  -
    destruct (node_abstractcell A cs ab an) as [cs1|] eqn:Hn; [|discriminate].
    destruct (abstractcell_sound E cs R FULL model ab an cs1 HC Hn) as [HC1 Hpc]. rewrite <- Hpc. exact (SAME ak _ s Hc HC1).
  -
    destruct (node_havocwords nx0 cs hws) as [cs1|] eqn:Hn; [|discriminate].
    destruct (havocwords_sound E cs R FULL model hws cs1 HC Hn) as (E' & Hag & HC1 & Hpc). rewrite <- Hpc.
    exact (CONT hwk cs1 s Hc E' R FULL model Hag HC1 eq_refl).
  -
    destruct (node_respell cs rsr rse) as [cs1|] eqn:Hn; [|discriminate].
    destruct (respell_sound E cs R FULL model rsr rse cs1 HC Hn) as [HC1 Hpc]. rewrite <- Hpc. exact (SAME rsk _ s Hc HC1).
  -
    destruct (is_ecall_at SEGS cs) eqn:Hec; [|discriminate].
    destruct (node_mmapin A LIMIT true cs) as [[[csa csb] cscs]|] eqn:Hn; [|discriminate].
    eapply (node_mmapin_sound true cs csa csb cscs E R FULL model); [exact HC | exact Hec | exact Hn | exact (CONT ihb csb s Hc)].
  -
    destruct (node_havoccell SEGS nx0 cs hcb hcn) as [cs1|] eqn:Hn; [|discriminate].
    destruct (havoccell_sound E cs R FULL model hcb hcn cs1 HC Hn) as (E' & Hag & HC1 & Hpc). rewrite <- Hpc.
    exact (CONT hck cs1 s Hc E' R FULL model Hag HC1 eq_refl).
  -
    destruct (is_ecall_at SEGS cs) eqn:Hec; [|discriminate].
    destruct (node_brk2s A LIMIT cs) as [[csa csb]|] eqn:Hn; [|discriminate].
    destruct (CHECK bfuel fuel lc csa bka) as [sa|] eqn:H1; [|discriminate].
    destruct (CHECK bfuel fuel lc csb bkb) as [sb|] eqn:H2; [|discriminate].
    destruct (shape_eqb sa sb) eqn:Hse; [|discriminate]. injection Hc as <-. apply shape_eqb_eq in Hse. subst sb.
    eapply (node_brk2s_sound cs csa csb E R FULL model); [exact HC | exact Hec | exact Hn | exact (CONT bka csa sa H1) | exact (CONT bkb csb sa H2)].
  -
    destruct (node_casedisj cs cjb1 cjb2) as [[csa csb]|] eqn:Hn; [|discriminate].
    pose proof (LCOK_bnd lc D E (m_fs model) HL) as Hgb.
    destruct (run_block_gc SEGS IT _ KC bfuel (cjp :: STOPS A) csa) as [ca|] eqn:Hra; [|discriminate].
    destruct (run_block_gc SEGS IT _ KC bfuel (cjp :: STOPS A) csb) as [cb|] eqn:Hrb; [|discriminate].
    destruct (node_diamond_join A nx0 (nxt cs) cjp cjrs ca cb) as [csj|] eqn:Hj; [|discriminate].
    destruct (diamond_join_sound (nxt cs) cjp cjrs ca cb csj Hj) as [Ja Jb].
    destruct (casedisj_nxt cs cjb1 cjb2 csa csb Hn) as [Na Nb].
    destruct (casedisj_sound cs cjb1 cjb2 csa csb E R FULL model HC Hn) as [[HC' Hpc]|[HC' Hpc]]; rewrite <- Hpc.
    + eapply run_block_gc_sound; [exact Hgb | exact Hra | exact HC' |].
      intros E' R' FULL' model' [Hag0 Hag1] HC1 Hfs.
      destruct (Ja E' R' FULL' model' HC1) as (E'' & [Hag2a Hag2b] & HC2 & Hpc2). rewrite <- Hpc2.
      rewrite Na in Hag1.
      exact (CONT cjk csj s Hc E'' R' FULL' model'
               (conj (env_agree_trans _ _ _ _ Hag0 Hag2a) (env_agree_trans _ _ _ _ Hag1 Hag2b)) HC2 Hfs).
    + eapply run_block_gc_sound; [exact Hgb | exact Hrb | exact HC' |].
      intros E' R' FULL' model' [Hag0 Hag1] HC1 Hfs.
      destruct (Jb E' R' FULL' model' HC1) as (E'' & [Hag2a Hag2b] & HC2 & Hpc2). rewrite <- Hpc2.
      rewrite Nb in Hag1.
      exact (CONT cjk csj s Hc E'' R' FULL' model'
               (conj (env_agree_trans _ _ _ _ Hag0 Hag2a) (env_agree_trans _ _ _ _ Hag1 Hag2b)) HC2 Hfs).
  -
    match type of Hc with context [AX2.deand ?x] => destruct (AX2.deand x) as [fe fsa] end. cbv beta iota in Hc.
    match type of Hc with context [node_fresh ?a1 ?a2 ?a3 ?a4 ?a5] => destruct (node_fresh a1 a2 a3 a4 a5) as [cs1|] eqn:Hn end; [|discriminate].
    eapply (node_fresh_sound_pf far 0 (Some (eaddz fe (- fsa))) cs cs1 E R FULL model); [exact HC | reflexivity | exact Hn |]. exact (CONT fak cs1 s Hc).
  -
    destruct (vis_slice A LIMIT cs vsb vsn) as [cs1|] eqn:Hn; [|discriminate].
    destruct (visslice_sound E cs vsb vsn cs1 R FULL model Hn HC) as [HC' Hpc]. rewrite <- Hpc.
    exact (SAME vsk _ s Hc HC').
  -
    destruct (node_kwrjoin cs kjb1 kjo1 kjn1 kjb2 kjo2 kjn2) as [cs1|] eqn:Hn; [|discriminate].
    destruct (kwrjoin_sound cs kjb1 kjo1 kjn1 kjb2 kjo2 kjn2 cs1 E R FULL model HC Hn) as [HC' Hpc]. rewrite <- Hpc.
    exact (SAME kjk _ s Hc HC').
  -
    destruct (node_introw nx0 cs iww iwfs) as [cs1|] eqn:Hn; [|discriminate].
    destruct (introw_sound E cs R FULL model iww iwfs cs1 HC Hn) as (E' & Hag & HC1 & Hpc). rewrite <- Hpc.
    exact (CONT iwk cs1 s Hc E' R FULL model Hag HC1 eq_refl).
Qed.

End Sound.
End APS.
