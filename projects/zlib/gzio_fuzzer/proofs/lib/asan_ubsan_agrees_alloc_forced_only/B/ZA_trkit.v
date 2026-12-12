(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_tr_emit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 72 of its 279 lines of code are new or changed and 318 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/ZA_trkit.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ZA_trkit () := KReplay.lz_vm "##OVI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1A6Shadow3acc!t#o3Lib6ImageA5bsegsC56Stdlib6ZArith6BinInt1Z2le!w@>Z01!vN25Logic2eq00!sz<6modulo!s~@2!s~83and!t#>2lt!sB<3add!sC<7div_modC!tC8no!s}>mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!x$;1!{j<:comparison!wM>7!sL%eK!sm;4list02I4!sg&9micr!ty$:ZM!s1';!s|%!{P$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!{2@!t_L2!vP<3nat!sEC1!vBN2!sRN1!x6B!yE=!sF%!x&76VarMap1t!v;8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!waC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x+8!t|37!sJF4K!uHL1!{=>5PExpr!sI8!st13Op2!y9?!us$!sF=!#<D&2!tZE!sIF3!sIE5!#>DF!wSG5!v9I3!sMI5!yt<8B!t@&!sH6!}i-CZ!sT$Checker_sou!zQ?bool!#B2-!sF81!t@A=!t@0!sR6!}A&4f!|+5!#9c$5False!#9@=3sub!t#69SatDivModCZ_mod_nonneg!s,&!sWCdiv!sW1!yKE4!#@t9x!#Cvp3Lib3Mem8bytes_at!#D{w4shad!t$x5sh_ok!t%x2z8!#B{78eq_ind_r!|uD!#<R%5!sOK7!#I@xSHB!#J_=N00C!#Lz?;bv_unsigned!sPA5bv_eq!sJA7bv_wrap!{E9or!t\C7Z_to_bv!sLA@!sL&!u/+".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Lemma le2_bytes : forall v : word, le2 v = [Z_to_bv 8 (bv_unsigned v); Z_to_bv 8 (Z.shiftr (bv_unsigned v) 8)].
Proof. intros. reflexivity. Qed.

Lemma rw_cells_read_c2_b0 : forall m A cs k v a,
  rw_cells bsegs m A cs -> cell_at cs k = Some (C2 v) -> a = wa (A + Z.of_nat k) ->
  ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 (bv_unsigned v)].
Proof.
  intros m A cs k v a [[Hwf Hb] _] Hc ->.
  destruct (cell_at_split _ _ _ (C2 v) Hc) as (pre & post & E & Hsz & _). subst cs.
  apply cells_wf_app in Hwf. destruct Hwf as [Wpre _].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes cbytes] in Hb.
  rewrite (bytes_at_ov_read bsegs m A _ k 1 Hb).
  2:{ rewrite !length_app, length_le2, (cells_bytes_length pre Wpre). lia. }
  rewrite skipn_app, skipn_all2 by (rewrite (cells_bytes_length pre Wpre); lia).
  rewrite (cells_bytes_length pre Wpre), Hsz, Nat.sub_diag. cbn [app]. rewrite skipn_O.
  rewrite le2_bytes. reflexivity.
Qed.

Lemma rw_cells_read_c2_b1 : forall m A cs k v a,
  rw_cells bsegs m A cs -> cell_at cs k = Some (C2 v) -> a = wa (A + Z.of_nat k + 1) ->
  ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 (Z.shiftr (bv_unsigned v) 8)].
Proof.
  intros m A cs k v a [[Hwf Hb] _] Hc ->.
  destruct (cell_at_split _ _ _ (C2 v) Hc) as (pre & post & E & Hsz & _). subst cs.
  apply cells_wf_app in Hwf. destruct Hwf as [Wpre _].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes cbytes] in Hb.
  replace (A + Z.of_nat k + 1) with (A + Z.of_nat (k + 1)) by lia.
  rewrite (bytes_at_ov_read bsegs m A _ (k + 1) 1 Hb).
  2:{ rewrite !length_app, length_le2, (cells_bytes_length pre Wpre). lia. }
  rewrite skipn_app, skipn_all2 by (rewrite (cells_bytes_length pre Wpre); lia).
  rewrite (cells_bytes_length pre Wpre), Hsz. replace (k + 1 - k)%nat with 1%nat by lia. cbn [app].
  rewrite le2_bytes. reflexivity.
Qed.

Ltac rd_c2 H kn b :=
  lazymatch type of H with
  | rw_cells ?segs ?m ?A ?cs =>
      let c := eval cbv beta iota zeta delta [cell_at csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in (cell_at cs kn) in
      lazymatch c with
      | Some (C2 ?v) =>
          let k := eval vm_compute in (Z.of_nat kn) in
          let RD := fresh "RD" in
          lazymatch b with
          | 0 => pose proof (rw_cells_read_c2_b0 m A cs kn v (wa (A + k)) H ltac:(cells_cbv; reflexivity) ltac:(reflexivity)) as RD
          | 1 => pose proof (rw_cells_read_c2_b1 m A cs kn v (wa (A + k + 1)) H ltac:(cells_cbv; reflexivity) ltac:(reflexivity)) as RD
          end
      end
  end.

Lemma Z8_eqm : forall x y, x mod 2^8 = y mod 2^8 -> Z_to_bv 8 x = Z_to_bv 8 y.
Proof.
  intros x y H. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. exact H.
Qed.

Lemma le1_Z8 : forall (w : word) v, bv_unsigned w mod 2^8 = v mod 2^8 -> le1 w = [Z_to_bv 8 v].
Proof. intros w v H. unfold le1. cbn [Z_to_le_bytes]. f_equal. apply Z8_eqm. exact H. Qed.

Lemma av8_write_le1 : forall m A a n i (w : word) v,
  u8arr bsegs m A (av8 a n) -> 0 <= i < n -> n <= arr_len a -> bv_unsigned w mod 2^8 = v mod 2^8 ->
  u8arr bsegs (write_to_mem m (wa (A + i)) (le1 w)) A (av8 (arr_set a i v) n).
Proof.
  intros m A a n i w v ARR Hi Hn E. rewrite (le1_Z8 w v E). apply (av8_write bsegs m A a n i _ v ARR Hi Hn eq_refl).
Qed.

Lemma shr8_small : forall X, 0 <= X < 2^16 -> 0 <= Z.shiftr X 8 < 256.
Proof. intros X HX. rewrite Z.shiftr_div_pow2 by lia. change (2^16) with (256 * 2^8) in HX. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. Qed.

Lemma b1_val : forall X, 0 <= X < 2^16 ->
  bv_unsigned (wz (bv_unsigned (Z_to_bv 8 (Z.shiftr X 8)))) mod 2^8 = wrap8 (Z.shiftr (wrap16 X) 8) mod 2^8.
Proof.
  intros X HX. pose proof (shr8_small X HX) as R.
  assert (E : bv_unsigned (Z_to_bv 8 (Z.shiftr X 8)) = Z.shiftr X 8) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  rewrite E, unsigned_lit by lia. rewrite wrap16_mod, (Z.mod_small X) by lia. rewrite wrap8_mod, Z.mod_mod by lia. reflexivity.
Qed.

Ltac pb_store ARR a n A idx v RNG :=
  let SOK := fresh "SOK" in
  pose proof (u8arr_store_ok bsegs _ A (av8 a n) idx (wa (A + idx)) ARR ltac:(lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av8_write_le1 m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(RNG)) as ARR';
      replace (A + idx) with E in ARR' by lia;
      let LN := fresh "LPB" in pose proof (av8_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNP" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.

Ltac ct_store_fc ARR fc dl n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok bsegs _ A (avct fc dl n) (2 * idx) (wa (A + 2 * (2 * idx))) ARR ltac:(rewrite avct_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (avct_write_fc bsegs m0 A fc dl n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * (2 * idx)) with E in ARR' by lia;
      let LN := fresh "LCT" in pose proof (avct_zlength (arr_set fc idx v) dl n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set fc idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.
Ltac ct_store_dl ARR fc dl n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok bsegs _ A (avct fc dl n) (2 * idx + 1) (wa (A + 2 * (2 * idx + 1))) ARR ltac:(rewrite avct_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (avct_write_dl bsegs m0 A fc dl n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * (2 * idx + 1)) with E in ARR' by lia;
      let LN := fresh "LCT" in pose proof (avct_zlength fc (arr_set dl idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set dl idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.

Ltac close_lens_with LENS U :=
  let l1 := fresh in let l2 := fresh in let l3 := fresh in let l4 := fresh in let l5 := fresh in let l6 := fresh in let l7 := fresh in
  let l8 := fresh in let l9 := fresh in let l10 := fresh in let l11 := fresh in let l12 := fresh in let l13 := fresh in
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
  constructor; U; dsred; rewrite ?arr_len_blit, ?arr_len_set, ?arr_len_fill; assumption.

Fixpoint c2s (ws : list word) : list cell := match ws with [] => [] | w :: r => C2 w :: c2s r end.

Lemma c2s_wf : forall ws, cells_wf (c2s ws).
Proof. induction ws as [|w r IH]; cbn [c2s cells_wf cell_wf]; [exact I| split; [exact I| exact IH]]. Qed.
Lemma c2s_bytes : forall ws, cells_bytes (c2s ws) = u16s ws.
Proof. induction ws as [|w r IH]; cbn [c2s cells_bytes cbytes u16s]; [reflexivity| rewrite IH; reflexivity]. Qed.
Lemma c2s_size : forall ws, cells_size (c2s ws) = (2 * length ws)%nat.
Proof. induction ws as [|w r IH]; cbn [c2s cells_size csize length]; [reflexivity| rewrite IH; lia]. Qed.

Lemma u16arr_to_cells : forall m A ws, u16arr bsegs m A ws -> rw_cells bsegs m A (c2s ws).
Proof.
  intros m A ws [Hb Hw]. split; [split|].
  - apply c2s_wf.
  - rewrite c2s_bytes. exact Hb.
  - rewrite c2s_size, <- u16s_length. exact Hw.
Qed.
Lemma u16arr_of_cells : forall m A ws, rw_cells bsegs m A (c2s ws) -> u16arr bsegs m A ws.
Proof.
  intros m A ws [[_ Hb] Hw]. rewrite c2s_bytes in Hb. rewrite c2s_size, <- u16s_length in Hw. split; assumption.
Qed.

Definition ctw_z (fc dl : arr) (n : Z) (k : Z) : word := if Z.even k && (k / 2 <? n) then wz 0 else ctw fc dl k.

Lemma avct_fill : forall fc dl N n, 0 <= n <= N -> N <= arr_len fc ->
  avct (arr_fill fc 0 n 0) dl N = map (ctw_z fc dl n) (zseq (2 * N)).
Proof.
  intros fc dl N n Hn HN. unfold avct. apply list_ext_nth.
  - rewrite !length_map. reflexivity.
  - intros k Hk. rewrite length_map, zseq_length in Hk.
    replace k with (Z.to_nat (Z.of_nat k)) by lia.
    rewrite !map_zseq_nth by lia. f_equal. unfold ctw_z, ctw.
    destruct (even_div2_cases (Z.of_nat k) ltac:(lia)) as [[E D]|[E D]]; rewrite E; cbn [andb]; [|reflexivity].
    rewrite arr_get_fill. unfold arr_inb.
    destruct (Z.ltb_spec (Z.of_nat k / 2) n) as [C|C].
    + replace ((0 <=? Z.of_nat k / 2) && (Z.of_nat k / 2 <? 0 + Z.max 0 n) && ((0 <=? Z.of_nat k / 2) && (Z.of_nat k / 2 <? arr_len fc))) with true; [reflexivity|].
      symmetry. rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt. lia.
    + replace ((0 <=? Z.of_nat k / 2) && (Z.of_nat k / 2 <? 0 + Z.max 0 n) && ((0 <=? Z.of_nat k / 2) && (Z.of_nat k / 2 <? arr_len fc))) with false; [reflexivity|].
      symmetry. rewrite !andb_false_iff, !Z.leb_gt, !Z.ltb_ge. lia.
Qed.

Lemma zseq_122 : ltac:(let v := eval vm_compute in (zseq 122) in exact (zseq 122 = v)).
Proof. vm_compute. reflexivity. Qed.
Lemma zseq_78 : ltac:(let v := eval vm_compute in (zseq 78) in exact (zseq 78 = v)).
Proof. vm_compute. reflexivity. Qed.

Lemma arr_fill_unfold : forall {X} (a : parr X) ofs n v, arr_fill_nat a ofs (Z.to_nat n) v = arr_fill a ofs n v.
Proof. reflexivity. Qed.

Ltac mv_group LEM H MUx :=
  lazymatch type of MUx with
  | munch ?W ?ma ?mb => apply (LEM _ ma mb _ _ W) in H; [ | exact MUx | cbn [disjoint_from]; slia ]
  end.

Ltac fix_lit_store :=
  try (lazymatch goal with
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) =>
           change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z)); mem_after_store
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?z)) _) =>
           change (Z_to_le_bytes 4 z) with (le4 (Z_to_bv 64 z)); mem_after_store
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 1 ?z)) _) =>
           change (Z_to_le_bytes 1 z) with [Z_to_bv 8 z]; mem_after_store
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) =>
           change (le1 (Z_to_bv 64 z)) with [Z_to_bv 8 z]; mem_after_store
       end).

Ltac br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?signed_wz, ?unsigned_lit by lia.
Ltac br_solve := br_norm; solve_cond_rec.
Ltac br_true :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true; [cbv iota| symmetry; br_solve]
  end.
Ltac br_false :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; br_solve]
  end.
Ltac bool2prop K :=
  repeat first [ rewrite Bool.negb_true_iff in K | rewrite Bool.negb_false_iff in K ];
  first [ apply Z.ltb_lt in K | apply Z.ltb_ge in K | apply Z.leb_le in K | apply Z.leb_gt in K | apply Z.eqb_eq in K | apply Z.eqb_neq in K ].
Ltac br_cases K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; unfold bv_eqb, bv_ltu, bv_lts, bv_leu in K; rewrite ?signed_wz, ?unsigned_lit in K by lia; bool2prop K
  end.

Ltac shl_norm :=
  rewrite ?Z.shiftl_mul_pow2 by lia;
  change (2 ^ 1) with 2; change (2 ^ 2) with 4; change (2 ^ 3) with 8.

Ltac strip32 :=
  repeat match goal with
  | |- context [bv_swrap 32 ?z] => rewrite (ZG_dkit.bv_swrap32_id z) by lia
  | |- context [sx32 (Z_to_bv 64 ?v)] => rewrite (ZG_dkit.sx32_wz v) by lia
  | |- context [zx32 (Z_to_bv 64 ?v)] => rewrite (ZG_dkit.zx32_wz v) by lia
  end.
Ltac zs2 := zstep; strip32.

Ltac zsb := zstep; cbv beta.

Ltac reg_as e e' := replace (Z_to_bv 64 e) with (Z_to_bv 64 e') in * by (f_equal; lia).

Lemma bv_eqb_wz : forall a b, - 2^63 <= a < 2^63 -> - 2^63 <= b < 2^63 -> bv_eqb (Z_to_bv 64 a) (Z_to_bv 64 b) = (a =? b).
Proof.
  intros a b Ha Hb. unfold bv_eqb. destruct (Z.eqb_spec a b) as [->|NE]; [apply Z.eqb_refl|].
  apply Z.eqb_neq. intros E. apply NE. apply bv_eq in E. rewrite <- (ZG_dkit.signed_wz a Ha), <- (ZG_dkit.signed_wz b Hb), E. reflexivity.
Qed.

Ltac br_cases_s K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; rewrite ?bv_eqb_wz in K by lia; bool2prop K
  end.

Tactic Notation "callx" uconstr(SPEC) "drop" ne_hyp_list(HS) :=
  lazymatch goal with
  | |- evt ?segs _ (MS _ _ _ _ _ ?m _) => eapply evt_cut; [ eapply SPEC | clear HS; post_call segs m ]
  end.

Definition shz_or (RT : rt_sig) (Σ : rts RT) (p n : Z) : Prop :=
  forall (m : mem) (E : Z) (a : word), ART RT Σ m -> p <= E < p + n -> a = wz (Z.shiftr E 3 + SHB) ->
  ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 0].

Lemma shz_acc : forall (m : mem) p n E, acc bsegs m p n -> 0 <= p -> p mod 8 = 0 -> n mod 8 = 0 -> p <= E < p + n -> bytes_at bsegs m (shad E) [z8].
Proof.
  ltac2:(KReplay.run1z (kr_t_ZA_trkit ()) [] "#$]Zp%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s$'g002;Q10Q11Q15O1S16O1S17O1pB1000g002]S18Q!s%$g003;g004TS19f3f2f1O4g0061S1:g006MS1;f3O2S1<g006kS1=!s]%7ES1>f4g007eS1?!t:&@O2Q1;O3S1AQ1Ag008CS1BQ1:f6f4O2g008^S1C!s^$9:S1Df6f5O2O2!sB$9WS1Ef5Q1@!s5$:8Q!t<$Q1@!s{&FO1S1G!s<%f6Q1Dg00:QS1HQ1@g00:nS1If6!sf$S1JO2Q1>!s5&O2O3!uw+;KS1K!s?&Q1CQ1;!sY&LQ!t{$!s7$>f7!s<&M!sL&M!sp&!sn+<2S1N!sM&!sH$!tv$2S1O!sn$!s7%>f8!sn&PO2!t'$P!sL$!sn/YS1Q!sM&Q1F!ul'If9Q!vp+!sS+=?S1R!s@+!sS+>f:!t5&Sf:!sU'Q1I!s=+T!sM&!ub%!s3$Ef=!s3&!vr'>Q1DQ!vm$Q1If>!sa&U!vh%>!vh2Q1K!s:&Q!vX2?!s_&V!v6&V!vX0Q1N!sH&Q!vH2@!s^&W!vH&W!vH0Q1Q!sH&!vC0A!s[&X!vF-Q1R!s>&!vA0B!sQ&YfB!vA/!s='Z!sM&C!s6&[!vD&E!vD2F!vD0F!sT&\!vD%F!vD6F!vD8G!s_&]!vD&]!vD4G!vD8H!s^&^!vD&^!vD4H!vD5I!s9&!vA0I!vA5J!s9$fJ!v>/!s:%S1_!sJ&K!s]&8f5g00=eS1`g00>?g00>e!|\'!uf$eS1aO1S1b!uo+f0!ud$f0!sK&S1cf=Q!sL%d!sL,8O2S1eQ1C!{}&O2S1ffE!sO&g!sO,!tW$C!y-&O2S1hQ!#53&!s%5g00?FS1ig00?fS1jg00@RS1kg00A>S1l!sI%AgS1m!s1%BP!s-%C1Q13O1O2S1ng00COS1o!s@%D8S1pQ!s%:g00DWS1q!#7Q$rO1S1sO1S1tO1S1uO1S1v!sA%wO1S1xO2S1yO3Q!tW$Q!tR$Q1nQ!t9$Q1wO2S1z!sE<rO2S1{!sE<pQ!tU$2S1|O3S1}!s>'qO2S1~O3!s$%Q1k!sf'!s]+xO1O2!s<'y!s/'z!t6:vO2S20!tU,!s<%tO2S21!s:1sO2S22Q1{!tK'O3O3g00E6S2!se+|Q1~!s<%bS24O2S25!yq%iQ1jQ!sN+20!t&1u!u$+21Q!uU'Q2!#9y$FNS26Q1jO1!t@&FnS27!s7$g00GNS2!yE$!s+-g00GlS29Q18f8O2f4g00HJS2:Q18O1O4f2Q!sC%6O2O4f1!sb/!s@&9O2f5Q!sX,3!s>&7O2O4O!sw$hS2;!sE$g00IFS2<g00IjS2=!s;'JUS2>g00K4S2?Q2?g00KTS2@Q2<Q!sL&Q2>Q!sB$Q2@g00L4!s?;XS2A!sB:M<S2B!ul%MgS2C!vp$@O2S2Dg00NJS2EQ!s<&;O2S2F!u5$O1S2GO7O6S2Hg00OQS2IQ2?O1Q!t79Q!t2'P3S2J!st$3O2S2KQ2Eg00PVS2L!sG%Q9S2M!vh$DQ!sP$g00Q\S2NQ14O1O2O3!s=%Q1!y7$OO3O4Q!tZ$8Q!tR+!v@8!s=<HQ!u3G!tE&2N!~{'2PQ2EQ!u-$Q!u%1Q15!tw-2NQ12!s[%1S2QO2S2R!u+Mg00RAS2S!tg9!t~@Fg00ReS2T!tW,!u4'1S2UO2S2V!tU&!spBVg00SLS2WQ2D!u/'7!w5~!w5,12!u&,O2S2X!w:=2!w_+YO3Q2V!y0O!v}WKQ2TQ2X!v`IXQ2W!u-'KQ2PO3S2Z!viM!t&@R!v2$F!tW+!sr_O!sr:!v?]!wr/YQ2DO3!#3V&?Q2UO1S2[O2S2\O3S2]!vkI]!vk$!v],O8!s$/g00T3!se,@O2S2^g00TUf0f2Q1`g00UGS2_g00UgS2`O2Q1=Q!s6$VGf0f2O2Q2`O3dg00W3!ty$;f1O3O4S2ai204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6i274__x5!s4$7i284__x6!s4$8i294__x7!s4$9i2:4__x8!s4$:i2;4__x9!s4$;!u2$!s%;Fg00WR!#D#$S2b!#Fm%1!#Fm'f9O2S2cf4!#F],!sM+4Q1DQ2cf6!#Fz-f!sF,9!sm,5O2f:!sM/BQ1:f4f9!#CS$9Q1Df4!so$2!wP%!se%;O3S2dQ2!#DV%f7!sx%!#MP&!yL%e!#Gt$2eQ1Df7f9!sk%!t7%!s+J123!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;f0f5f<fBfNf;f4fOfCfPf:fAf1fHfIfJfKO@i2<7__arith!xx$<i2=2H0!s2$=i2>2H5!s2$>i2?3H1!s?%?i2@2r1!s2$@i2A2q!s2%Ai2B3H13!s3$Bi2C3H12!s3$Ci2D3H1!sM%D!sk'E2H9!s2$Ei2F2r!t'%Fi2G2q!s2%Gi2H2H8!s2$Hi2I2H7!s2$Ii2J2H6!s2$J!tn'K2H4!s2$Ki2L1r!s1$Li2M1q!s1$Mi2N2H!tj%Ni2O2H!ti%Oi2P2H!th%P!s+$=i2Q1H!s1$Q!xD1Q1I!#Ua%!xL/f!xL&f!xL%!y9&f5g00WoS2g!sb'J!s[,f8O2g00XLS2h!yA$f4O3!#ND&!~i$i!#NR+!#S^$!#Mb'!sX&O2Q1eQ!sN,S!yg1g00Y=S2j!sR8T!sR1!||,!#EZ%Q!#EQ%!#D\/2O2S2kf1!s5&3O2S2lO4Q!#DO%!#:SoY!#7:3K!#7:%\O3S2m!#7#Hm!#:l,YQ2P!#<Y+!#9%aFQ2Tg00Yn!t5'YO3S2n!tdIn!td$P!#8e,Q2^Q2a!z/$!{^%!zL%!#6~$!#6v$!#6n$5!#5n,!zV$!#5]%!#Qp%!zN&o!zN&oQ1Df1f2!#4a&!#U=&!zP'f1!s\/p!xO%q!sc&qf3!#4R/!#4-1f0f;f<Q1Tf4O!}+%<i2R6__sat!~2%Ri2S7!s6$!#3<%Si2T!s7&!uV%T!{j$ZQS2rQ17!s%$Bg00ZkS2sQ19f:g00\HS2tQ1Df9!u,+Q1I!#]v'!|^+9O!u4$uO1Q1iQ17f0!{2$7O1S2vO3S2wO4g00]bS2xf0Q2uO2O2i2U1b!vw$UO2Q!tT-Q!tO%;Q!tJ%:!tJ08!tJ3:!tJ%yO1Q2wO4Q!t0%y!v]%012U!su-f8!tp'g00_=S2zQ!tn%{O4f0!tL0=!tL&<!tL-T!tE-<!tE%|!tE1|!xZ'!sk%>!sk&=!u90;!u93=!sr%}!v]+1!te$!s|%1Q2}O2!sw&?Q2tf<O1Q!u$&!s<%@!t5&?!t50=!t53?!zI$!t2'3!t2-4Q1Df@!sd-U!s]-!#]R$2Q2hfAQ1@f=O3!#4{,Y!#5p-!#_G&:Q1;fAO2S2~!sQ-[!#5N12j!sW'!sM0I!#_T&30!#6#7!#5|9kf1!#SS+!#5m+!#4QBE!#4Q,n!#4Q'!~rG!~i'=!se$!~M%Q2gQ2of1O!#`}&!}o+f0fEQ!uH%212<!}[%!}P%!}E%!#_W&!x,'?!x,2S31Q1DfAQ2gQ31fA!t1%g00`US3!#f<$DfB!xp0@!si43fB!z`%8!yQ&DQ2tf0!y'+7!y'&i2V1z!u]$Vf2Q33f0O6!sX&CQ2tQ33!sY+6!y^'!tS+C!tS-X!tL/4fC!tL+xf8f0!}Y&!t2$4f1O6Q2xf7Q34O2Q1E!#e\%!#e<+C!#D^'!vh$!yh$!#e'-!yN%!#e'2D!yd&5!#6Z$3!#?%$!#e'-!sH%!#e'2!#fb$S36!{8%36!#e'3!#g+&!#d['\!#d|1F!sG3]fG!#du-!#fn%37!sC$^!s+$EQ2p!s=&8!uq+!#9%%!x:0!#Gd+Q1IQ3!#@6&Q1>!s3,!t;'S3:Q1K!s>'S3;!vC2!t-&3!t-/<!sR&=!vV&=!vV0S3>Q1NQ!sL+?!v]2!sx&4!sx/!#l;%3A!vp&A!vp0S3BQ1QQ!sL+C!#h|-!su&5!su/!w}'!w9+S3EQ1RQ!s?&S3F!#i>-!sh&6!sh/!#jl%3!w[+S3H!vk$!w_'I!sb07!sb,!sF&!#VS$EfQ!tY&!zh'R!wb/fR!vX&Q1>!s2+!zv/!s:%!zv3S!t2&K!wF&!#k&$!zv/!sH%!zv3!#:D$S3L!w+&L!zv4!#:f%!#l{-U!vj3Q1R!s;+!#l{,!#qn$fV!{+/!s:%!sG&W!s3,EfY!v52Z!v50Z!v5-Z!v56Z!v58[!uU&!#w&%3M!v54[!v58\!s^&N!v5&N!v54\!v55]!v57]!v55^!v5%^!v5/!s:%S3O!sJ&_!s6&P!s6$bQ1cQ1dQ1fQ1gQ1hfM!#o0$3Q!ud+fH!uY$!#qr%O2S3R!sa$!s%+iQ1j!#kf+22Q1}O3S3S!#i|+1~Q1|!#i^%O!#jB31{!#js'g00a3!#dw$a\!s9$!uY$!#jF-Q!#jA,!#<k2!s+%!#<l$f2!#L#/4O2f4!#=0+!#j'$!#L$zFQ!#cO'12Q2QO1O2S3T!#J9G3TQ!#cB~!#cB4m!#c,6PO3Q3T!#bu7!ss@!#al'YO3!s~-P!s7$!ss+!#L\N!s+$6Q!z00BQ1<Q1C!#8w%O2!#Zj'Q!#:,,f4O2S3Uf5!~,/!|8%Df2f3O2!#Zl$3!sF,!s++!#Y_7f0fCfDg00bEfKf2fIO6!#A|,=!s+$>!s+$?i2W3H1!#Y+$Wi2X2r!#BO$Xi2Y2q!s2%Yi2Z3H1!#X#$Zi2[3H1!#X$$[i2\3H1!t+%\!sk']3H1!#M|$]!s+$@!s+$A!s+$B!s+$C!s+$!#YP%!s+$E!s+$F!s+$G!s+$!#Wy$I!s+$!#Y+%!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!#Xb%!s+$Q!#EB&tfBO1!#Ij$!w8$!#6#%2[O2O1O3S3VeQ3V!#Bo%!sM+3!#Q],O1Q!#D1'Gf0!#CQ%:!#CQ%!#Bs'2tfCO1!#D',F!s9&!sW&9!sW&g00c^S3WQ10!#D{$0f1O1!yE$=Q10f2O1f1f0O3!u8%g00d<S3Xf3f2O2Q!s/$1O2O3S3Y!yF03Xf2f1!sI%2f0O2!sh&0f3O1!sA$!#=N'ZQ3Y!sB&4O1!t$$!sB&g00dff2!tO%f0n20010!s#$12!s-%0i2^2b!{i%^i2_2b!#ea$_i2`1n!s1$`Q!uT43Z!z\$^!s+$_!s+$`f0Q16f;Q2z!wD%g00eJQ1!#Di$!{h$!uN&Q16f<O2S3[f0O!},%Vg00f0!sH0;O2S3!#E'$!vk$!#:m$;Q3\!#;C%\!}>'1C!#@5'Q1I!#Ep'@!#@=-!s]$O!#dl%Q3[!#dm$3]f3Q3]f0!tS$=!uX%!t:/[!t:&[!t:8\!t3,S3!#;9$!sY$O2!sl1!uF$=O2S3_!sv&_!sv73!#BB,S3`!sv&_!u+,!sn$>O!#=&$f0!t03?O2S3a!t0&a!u$8_!v54!s`$!sP&E!$-J'!#@C&L!#@C/L!sD$S3bO2Q1>!s5&!#@F0!s:%!#@F2!#@6$S3c!tk&c!s`&!#@F+!sH%!#@F2N!s^&dO!#@F$d!#@F3!sH%!#@F/O!s9&!#@F/O!sN3>fP!t'&efP!#@I-!s=%!sJ&!#FZ$S3f!wF$8Q3:Q3;Q3>Q3?Q3BQ3CQ3EQ3FQ3HQ!#GV$!#G<'Z!vh2[!vh0!yf+3M!v^1[!v^5!#C<$CQ3N!vT4\!vT8!#C&$S3g!vT&g!vT4!#CL23O!vM2^!sG3Pf_!vC/_!vC/`!s3,Efb!un2c!un0!xg'Q1>!s2+!uu/c!uu51>fd!uG&h!v#&h!v#4d!v#8e!s^&i!v#&i!v#4e!u^21Iff!s9&!v-0f!sN3>fg!s9$fg!v5/g!v5/h!s3,!#Fo2Q3QQ!#FO/!#FL&3S!$3:,{!#F>%!$1Z$!#EX'!#EV?3!s6'lf3!#EO2!sO3kO4!#Ea~2K!#hdHK!#EQ/S3j!#ET~!#ET$!#EN-V!#lM+!#Ej53TO3Q2K!#EjT\!ss$K!#ETW!y/-c!#E<,<Q1DQ3Uf2!#E232[f!#D}Cf0fDfKfCf2fIO!#DS$!#Dr-!#B{$!#CS$[!s+$X!s+$Yi2a3H!u$&ai2b3H1!#k,$b!s+$Z!sX-!#Dd$!#DQ-W!s+$!#Di$!#D]4!#DQ-!#Di-!#D]4!#DQ-!#Di$!#DQ=[!#>M/!#:q&@!#;>-O3!#`A&!#<k'b!sI2!sD$Cf0!#;i%CO!#js&Vf1Q2[f0O6Q1CQ2[!sG&!#b;$2hfOQ1@fK!#gO-3e!#3z'!sF&O!#gO&OO2S3k!sQ-fO!#fv02j!sW'!sM/1I!#:9%!sT21!#gI59Q18f1O2!~HD!{6CW!~1/!$2NuF!t11!~g1!#3IB!$0c,!|{E!xJ%!x4%2!#A}'!vC$1C!#tK%O!$&I&!#8Z-!|k/!y1+GO2f4f7O!#}x$!#iU5!s+$!#LZ$Q!tO$K!s+$Nf1f0O2!#Hc/!s/&!sF$Qf0O1n201!s;&!sC%!s4$!tH%g00f!#H0'O2g00g0!s5+6!#3=&\!sS%Q2zO2O3e!#v3%!|<%7f:Q2z!{t&7Q2z!s+$sQ19fIQ2tfFO!#rA+1Q3`O!#qC&KQ2tfHO!#qC$i2c2OK!v4$ci2d2HB!s2$d!u<$!#t2&HQ2tfE!sX&Q2xQ2zQ3^O2f!#K6$c!s+$df;f0f1f3O8i2e2E!#3j$e!s+$d!v_'2!sT$!s8/!sf-!vq&1!vq:!ta%!sL%i2f1x!v~-12112f000i2g1!tB%gi2h2G!yX%hi2i2HE!sh$ii2j2N!$2q$ji2k2P!s2%ki2l2P!t:%li2m3ACC!s3$mi2n1!sb%!#Mk%i2o1p!s1$oi2p1m!s1$po").
Qed.

Lemma shz_or_sub : forall RT (Σ : rts RT) p n p' n', shz_or RT Σ p n -> p <= p' -> p' + n' <= p + n -> shz_or RT Σ p' n'.
Proof. intros RT Σ p n p' n' H H1 H2 m E a HA H3 Ha. exact (H m E a HA ltac:(lia) Ha). Qed.

Section ShzOr.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma shz_or_live : forall Σ p n, (forall m, ART RT Σ m -> In (p, n) (rt_live RT Σ)) -> p mod 8 = 0 -> n mod 8 = 0 -> shz_or RT Σ p n.
Proof using AF.
  intros Σ p n HIN Hp Hn m E a HA HE ->. exact (shz_rd RT AF Σ m p n E _ HA (HIN m HA) Hp Hn HE eq_refl).
Qed.

Lemma shz_or_lits : forall Σ p n n8, In (p, n) ACC_LITS -> 0 <= p -> p mod 8 = 0 -> n8 mod 8 = 0 -> 0 <= n8 <= n -> shz_or RT Σ p n8.
Proof using AF.
  intros Σ p n n8 HIN P0 P8 N8 Hn m E a HA HE ->. change (Z_to_bv 8 0) with z8.
  pose proof (proj1 (List.Forall_forall _ _) (af_acc_lits RT AF Σ m HA) _ HIN) as ACC. cbn [fst snd] in ACC.
  apply (u8ro_read bsegs m (shad E) [z8] 0 z8); [| reflexivity| lia| unfold wa, shad; rewrite Z.shiftr_div_pow2 by lia; f_equal; change (2 ^ 3) with 8; lia].
  exact (shz_acc m p n8 E (acc_sub bsegs m p n p n8 ACC ltac:(lia) ltac:(lia)) P0 P8 N8 HE).
Qed.

Lemma shz_or_static : forall Σ p n, 0 <= p -> p mod 8 = 0 -> n mod 8 = 0 ->
  (forall i, 0 <= i < n -> client_static (p + i) /\ ~ (0xcd330 <= p + i < 0xce6b0)) -> shz_or RT Σ p n.
Proof using AF.
  intros Σ p n P0 P8 N8 CS m E a HA HE ->. change (Z_to_bv 8 0) with z8.
  pose proof (af_acc_static RT AF Σ m p n HA P0 CS) as ACC.
  apply (u8ro_read bsegs m (shad E) [z8] 0 z8); [| reflexivity| lia| unfold wa, shad; rewrite Z.shiftr_div_pow2 by lia; f_equal; change (2 ^ 3) with 8; lia].
  exact (shz_acc m p n E ACC P0 P8 N8 HE).
Qed.
End ShzOr.

Ltac solve_load_shzo :=
  first
  [ solve_load_shz
  | match goal with
    | |- context [ov_read_bytes bsegs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1] =>
        match goal with
        | OR : shz_or ?RT ?Σ ?T ?n, AM : forall m', munch ?W ?m0 m' -> wmono bsegs ?m0 m' -> ART ?RT ?Σ m', MU : munch ?W ?m0 m, WM : wmono bsegs ?m0 m |- _ =>
            rewrite (OR m E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) (AM m MU WM) ltac:(lia) eq_refl)
        | OR : shz_or ?RT ?Σ ?T ?n, HA : ART ?RT ?Σ m |- _ =>
            rewrite (OR m E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) HA ltac:(lia) eq_refl)
        end; fold_lit_load; load_post
    end ].
