(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS ; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/InitMem.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Bytes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_InitMem () := KReplay.lz_vm "#$&bI47Corelib4Init9Datatypes3nat00!sE<4lis!sF$5stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3!ty25Logic2eq!u;>6option00C46Stdlib5Lists4List9nth_errorK!sfC1C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1P7InitMem8WithSegs<str_ptrs_nth!t5}8str_base!vd:x!vd/!x64Z!w&4!s^%3and00!u+~!v;'C5!x-&6ZArith6BinInt1Z3add!sC<2le!z[>Z01!s`<6of_natC!y/<length!t+@2C4ELinuxProcessSemantics?!s<23Run?total_arg_bytes!tH,!zp%7ListDef6firstn!tg23Nat3addK!~K@2!sEA1!tB;5skipn!vJ=to!vJ%!udI;StackLayout?flatten_strings!w6<3app!u4<!#4Y$2C!#4Y?7Z_to_bv!slB!~H~9argv!{4%!tx@;bv_unsigned!vsWAbuild_stack!yc&9!uJh3Lib3Mem8!s{$_at!y%=modulo!}l=opp!w/}:img_!}W%!tP=sub!tP}F!{>2!t\'!t?|6lsb_eq!t/}3ls!vN~;!#:<&_ge!{YW7la_rs!uv~s8head_len!u{~!t1'_ge!zv=mul!tQ}4argc!t,~envc!#CrF1!xsW9auxv_size!~7~!#==1_nonneg!wu<=mod_pos_boun!#=52!#F@+!#?o34Znat5Nat2Z9i!t4'I!#FC&9micromega:ZM!s1';!s`%!ue$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'!#HJ+!su35eKind!#KH<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!#NF-!sF81!t@A=!t@0C!y7<4fin!#H@>t!{K83and!tP89SatDivModCZ_mod!{Q&!s,&K!{XM2!x$D5Psatz06!sOK5!sOK7!sOK2!uFN1!}x@3!sD@2!}xF8!{PI3!|BE2!#SEC2!skE!t6F5!sIE4!wPK4!sr>3Pol01!#OA?3!w#F5!sJF3!wKI1!#9/9x!#Nr-!s@-8eq_ind_r!#Mf;:!w`%_map!#O\:3!sB$!tm&!#Y,,=!#Y,'!sd1!#Q?+mi!#QV7sub!~_6;ZifyClasses;rew_iff_rev!#A8=i!#QB<3max!t3B5mkrel!vV87iff_sym!#<|=7inj_iff!t3B6mkapp2!so+5!sn$8PeanoNa!vE,!t7B!vh$!uDCapp!sK68ZifyInst@!#Wq$_!#TT$_eq!tc@sub!tc>;inj_sub_max!wJ<8max_spec!#\Y8or00!sb>in!sb$!|KF6!z\7<!#N$$_!#WY$!z}7!sG&!#Y>7!|M&!zA%fl!wBB3inj!w@?7Inj_Z_Z!smB7!{\&C;!#P+{Piece!#Rv$p!s1$!#Uhq3le8!syoArr4u64s!#Z'}envp_addr!t2~!t2$ptr!u>~:auxv_word!vK~!#Mp$!vK~egs8rnd!t1%!#a~Vat_random!#dl&!#PMUed!sj&!u[~env_bas!#QX}8xfn!t1%!#=n96repeat!tP}>!#aU&_slic!#n/3Peano2le!#8T4!#9_,6inj_le!#:I?!#lh5!#<-2add!#8076!#AW$!#8n6:!#8n%app!sa85proj2!#6>q<!vQ+!#=c-!#tZ-app_assoc!#<%;7div_mo!ug93no!#f+<3div!#Pk;:comparison!#Pq=!sL/2!#F+74True01!vWn9LiaTuning9zify_done!#MwM!#I:F7!#K9D6!#@t75False!#@w=6shiftr!#lx@:bv_extract!#KU=N!#tv=4of_N!sD<:!tS%_0_r!sJ,N!sJ+Nat1N!|u$9!#32q>!uL&8_via64!tK<2le!#z4=N!#3I93N!#3G4!sF3!~}+!v:;=!v:&!wn'!#9GH6BvBase=Z_to_le!#:+$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Lemma extract_byte_eq : forall (v : word) (k : N),
  bv_extract k 8 v = Z_to_bv 8 (Z.shiftr (bv_unsigned v) (Z.of_N k)).
Proof. intros v k. apply bv_eq. rewrite bv_extract_unsigned, Z_to_bv_unsigned. reflexivity. Qed.

Lemma word_le8_le8 : forall v : word, word_le8 v = le8 v.
Proof.
  intros v. unfold word_le8, le8, word_to_le_bytes. cbn [Z_to_le_bytes].
  rewrite !extract_byte_eq. rewrite !Z.shiftr_shiftr by lia. cbn [Z.of_N Z.add].
  rewrite Z.shiftr_0_r. reflexivity.
Qed.

Lemma flat_map_word_le8 : forall ws, flat_map word_le8 ws = u64s ws.
Proof. induction ws as [|w ws IH]; [reflexivity|]. cbn [flat_map u64s]. rewrite word_le8_le8, IH. reflexivity. Qed.

Section WithSegs.
Variable segs : list Segment.

Fixpoint rw_bytes_b (A : Z) (bs : list byte) : bool :=
  match bs with
  | [] => true
  | b :: bs' =>
      match seg_rom segs (wa A), wview segs (fun _ => None) (wa A) with
      | Some b', Some _ => bv_eqb b b' && rw_bytes_b (A + 1) bs'
      | _, _ => false
      end
  end.

Lemma rw_bytes_b_sound : forall bs A (m : word -> option byte),
  rw_bytes_b A bs = true ->
  (forall a : word, (A <= bv_unsigned a < A + Z.of_nat (length bs))%Z -> m a = None) ->
  (0 <= A)%Z -> (A + Z.of_nat (length bs) <= 2^64)%Z ->
  forall i b, nth_error bs i = Some b ->
    mrd segs m (wa (A + Z.of_nat i)) = Some b /\ wview segs m (wa (A + Z.of_nat i)) <> None.
Proof.
  induction bs as [|b0 bs IH]; intros A m Hb Hm HA Hl i b Hn; [destruct i; discriminate|].
  cbn [rw_bytes_b] in Hb.
  destruct (seg_rom segs (wa A)) as [b'|] eqn:Er; [|discriminate].
  destruct (wview segs (fun _ => None) (wa A)) as [bw|] eqn:Ew; [|discriminate].
  apply andb_prop in Hb. destruct Hb as [Hbe Hb]. unfold bv_eqb in Hbe. apply Z.eqb_eq in Hbe. apply bv_eq in Hbe. subst b'.
  cbn [length] in Hl, Hm.
  destruct i as [|i].
  - cbn in Hn. injection Hn as ->. rewrite Z.add_0_r.
    assert (Hnone : m (wa A) = None). { apply Hm. rewrite wa_unsigned by lia. lia. }
    split. { unfold mrd. rewrite Hnone. exact Er. }
    unfold wview in *. rewrite Hnone. intros C. rewrite C in Ew. discriminate.
  - cbn in Hn. replace (A + Z.of_nat (S i))%Z with ((A + 1) + Z.of_nat i)%Z by lia.
    apply (IH (A + 1)%Z m Hb); try lia; [|exact Hn]. intros a Ha. apply Hm. lia.
Qed.

Lemma rw_cells_image0 : forall (m : word -> option byte) A bs,
  (forall a : word, (A <= bv_unsigned a < A + Z.of_nat (length bs))%Z -> m a = None) ->
  rw_bytes_b A bs = true -> (0 <= A)%Z -> (A + Z.of_nat (length bs) <= 2^64)%Z ->
  rw_cells segs m A [CB (length bs) bs].
Proof.
  intros m A bs Hm Hb HA Hl. pose proof (rw_bytes_b_sound bs A m Hb Hm HA Hl) as G.
  split; [split|].
  - cbn. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. split; [lia|].
    intros i Hi. destruct (nth_error bs i) as [b|] eqn:E. { apply (proj1 (G i b E)). } apply nth_error_None in E. lia.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|].
    intros i Hi. replace i with (Z.of_nat (Z.to_nat i)) by lia.
    destruct (nth_error bs (Z.to_nat i)) as [b|] eqn:E. { apply (proj2 (G _ b E)). } apply nth_error_None in E. lia.
Qed.

Lemma rw_cells_recast : forall m A cs cs',
  rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> cells_size cs' = cells_size cs ->
  rw_cells segs m A cs'.
Proof. intros m A cs cs' [[Hwf Hb] Hw] Hwf' Eb Es. split; [split; [exact Hwf'| rewrite Eb; exact Hb] | rewrite Es; exact Hw]. Qed.

Lemma wr_at_sub : forall m a n a' n', wr_at segs m a n -> (a <= a')%Z -> (a' + n' <= a + n)%Z -> wr_at segs m a' n'.
Proof.
  intros m a n a' n' (Ha & Hn & H) H1 H2. split; [lia|]. split; [lia|].
  intros i Hi. replace (a' + i)%Z with (a + (a' - a + i))%Z by lia. apply H. lia.
Qed.

Lemma rw_cells_of_parts : forall m A cs,
  cells_wf cs -> bytes_at segs m A (cells_bytes cs) -> wr_at segs m A (Z.of_nat (cells_size cs)) -> rw_cells segs m A cs.
Proof. intros m A cs Hwf Hb Hw. split; [split; assumption| exact Hw]. Qed.

Lemma bytes_at_eqa : forall m a b bs, bytes_at segs m a bs -> a = b -> bytes_at segs m b bs.
Proof. intros m a b bs H E. subst b. exact H. Qed.

Lemma bytes_at_slice : forall m a bs off k,
  bytes_at segs m a bs -> (off + k <= length bs)%nat ->
  bytes_at segs m (a + Z.of_nat off) (firstn k (skipn off bs)).
Proof.
  intros m a bs off k H Hk.
  rewrite <- (firstn_skipn off bs) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite firstn_length in H. replace (Nat.min off (length bs)) with off in H by lia.
  rewrite <- (firstn_skipn k (skipn off bs)) in H. apply bytes_at_app in H. destruct H as [H _]. exact H.
Qed.

Fixpoint segs_top (sg : list Segment) : Z :=
  match sg with
  | [] => 0
  | s0 :: rest => Z.max (Z.of_N (seg_base s0) + Z.of_N (seg_size s0)) (segs_top rest)
  end.

Lemma find_segment_high : forall sg a n, (1 <= n)%Z -> (segs_top sg <= a)%Z -> find_segment sg a n = None.
Proof.
  induction sg as [|s0 sg IH]; intros a n Hn Ha; [reflexivity|]. cbn [find_segment segs_top] in *.
  replace (Z.leb (a + n) (Z.of_N (seg_base s0) + Z.of_N (seg_size s0))) with false by (symmetry; apply Z.leb_gt; lia).
  rewrite andb_false_r. apply IH; lia.
Qed.

(* The initial memory of a launch: Linux's block from [sp] up to the stack
   VMA's end, zero bytes in [[stack_window_lo, sp)], nothing elsewhere. *)
Section Init.

  Variables (inp : ProcInput) (mbase : word) (ph : PhdrInfo) (entry sp : word) (draw : EntryDraw).
  Notation m0 := (wrap_mem inp mbase ph entry sp draw).
  Notation ent := (entry_stack_image inp mbase ph entry sp draw).
  Notation wlo := (stack_window_lo (in_kernel inp) mbase draw).

  Lemma init_at : forall a : word,
    m0 a = if (Z.leb (bv_unsigned sp) (bv_unsigned a)) then
             (if Z.ltb (bv_unsigned a - bv_unsigned sp) (Z.of_nat (length ent))
              then nth_error ent (Z.to_nat (bv_unsigned a - bv_unsigned sp)) else None)
           else if Z.leb wlo (bv_unsigned a) then Some (Z_to_bv 8 0) else None.
  Proof.
    intros a. unfold wrap_mem, stack_to_mem.
    destruct (Z.leb_spec0 (bv_unsigned sp) (bv_unsigned a)).
    - destruct (Z.ltb_spec0 (bv_unsigned a - bv_unsigned sp) (Z.of_nat (length ent))).
      + destruct (nth_error ent (Z.to_nat (bv_unsigned a - bv_unsigned sp))) eqn:E; [reflexivity|].
        apply nth_error_None in E. lia.
      + replace (Z.ltb (bv_unsigned a) (bv_unsigned sp)) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite andb_false_r. reflexivity.
    - replace (Z.ltb (bv_unsigned a) (bv_unsigned sp)) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite andb_true_r. reflexivity.
  Qed.

  Lemma init_at_block : forall a : word,
    (bv_unsigned sp <= bv_unsigned a < bv_unsigned sp + Z.of_nat (length ent))%Z ->
    m0 a = nth_error ent (Z.to_nat (bv_unsigned a - bv_unsigned sp)).
  Proof.
    intros a Ha. rewrite init_at.
    replace (Z.leb (bv_unsigned sp) (bv_unsigned a)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.ltb (bv_unsigned a - bv_unsigned sp) (Z.of_nat (length ent))) with true by (symmetry; apply Z.ltb_lt; lia).
    reflexivity.
  Qed.

  Lemma init_none : forall a : word,
    (bv_unsigned a < bv_unsigned sp)%Z -> (bv_unsigned a < wlo)%Z -> m0 a = None.
  Proof.
    intros a H1 H2. rewrite init_at.
    replace (Z.leb (bv_unsigned sp) (bv_unsigned a)) with false by (symmetry; apply Z.leb_gt; lia).
    replace (Z.leb wlo (bv_unsigned a)) with false by (symmetry; apply Z.leb_gt; lia).
    reflexivity.
  Qed.

  Lemma init_none_above : forall a : word, (bv_unsigned sp + Z.of_nat (length ent) <= bv_unsigned a)%Z -> m0 a = None.
  Proof.
    intros a Ha. rewrite init_at.
    replace (Z.leb (bv_unsigned sp) (bv_unsigned a)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.ltb (bv_unsigned a - bv_unsigned sp) (Z.of_nat (length ent))) with false by (symmetry; apply Z.ltb_ge; lia).
    reflexivity.
  Qed.

  Lemma init_stk : forall lo, (wlo <= lo)%Z -> (0 <= lo)%Z -> stk segs m0 lo (bv_unsigned sp).
  Proof.
    intros lo Hlo H0. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
    split; [lia|]. split; [lia|]. intros a Ha.
    assert (E : m0 (wa a) = Some (Z_to_bv 8 0)).
    { rewrite init_at, wa_unsigned by lia.
      replace (Z.leb (bv_unsigned sp) a) with false by (symmetry; apply Z.leb_gt; lia).
      replace (Z.leb wlo a) with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
    split. { unfold wview. rewrite E. discriminate. } exists (Z_to_bv 8 0). unfold mrd. rewrite E. reflexivity.
  Qed.

  Section Inv.
    Variable L : Z.
    Hypothesis SEGS_LOW : forall a : word, (L <= bv_unsigned a)%Z -> find_segment segs (bv_unsigned a) 1 = None.
    Hypothesis LSP : (L <= bv_unsigned sp)%Z.
    Hypothesis LWLO : (L <= wlo)%Z.
    Hypothesis IMGTOP : (bv_unsigned sp + Z.of_nat (length ent) <= UTOP)%Z.

    Lemma init_mem_inv : mem_inv segs m0.
    Proof.
      apply mem_inv_intro.
      - intros a Hs. unfold seg_addr in Hs.
        destruct (Z.lt_ge_cases (bv_unsigned a) L) as [Hl|Hh].
        + pose proof (Nat2Z.is_nonneg (length ent)). lia.
        + rewrite SEGS_LOW in Hs by lia. discriminate.
      - intros a b H. unfold ro_addr.
        destruct (Z.lt_ge_cases (bv_unsigned a) L) as [Hl|Hh].
        + rewrite init_none in H by lia. discriminate.
        + rewrite SEGS_LOW by lia. split; [reflexivity|].
          destruct (Z.lt_ge_cases (bv_unsigned a) (bv_unsigned sp + Z.of_nat (length ent))) as [Hl'|Hh']; [lia|].
          rewrite init_none_above in H by lia. discriminate.
    Qed.
  End Inv.

  Hypothesis IMGHI : (bv_unsigned sp + Z.of_nat (length ent) <= 2^64)%Z.

  Lemma init_stack_bytes : bytes_at segs m0 (bv_unsigned sp) ent.
  Proof.
    pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
    split; [lia|]. split; [lia|]. intros i Hi. unfold mrd.
    assert (EA : bv_unsigned (wa (bv_unsigned sp + Z.of_nat i)) = (bv_unsigned sp + Z.of_nat i)%Z) by (apply wa_unsigned; lia).
    rewrite init_at_block by (rewrite EA; lia). rewrite EA.
    replace (Z.to_nat (bv_unsigned sp + Z.of_nat i - bv_unsigned sp)) with i by lia.
    destruct (nth_error ent i) eqn:E; [reflexivity|]. apply nth_error_None in E. lia.
  Qed.

  Lemma init_stack_wr : wr_at segs m0 (bv_unsigned sp) (Z.of_nat (length ent)).
  Proof.
    pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
    split; [lia|]. split; [lia|]. intros i Hi. unfold wview.
    assert (EA : bv_unsigned (wa (bv_unsigned sp + i)) = (bv_unsigned sp + i)%Z) by (apply wa_unsigned; lia).
    rewrite init_at_block by (rewrite EA; lia). rewrite EA.
    destruct (nth_error ent (Z.to_nat (bv_unsigned sp + i - bv_unsigned sp))) eqn:E; [discriminate|].
    apply nth_error_None in E. lia.
  Qed.
End Init.

Lemma init_mem_inv' : forall inp mbase ph entry sp draw L,
  (L <= bv_unsigned sp)%Z -> (L <= stack_window_lo (in_kernel inp) mbase draw)%Z ->
  (bv_unsigned sp + Z.of_nat (length (entry_stack_image inp mbase ph entry sp draw)) <= UTOP)%Z ->
  (segs_top segs <= L)%Z ->
  mem_inv segs (wrap_mem inp mbase ph entry sp draw).
Proof.
  intros inp mbase ph entry sp draw L H1 H2 H3 H4. apply (init_mem_inv inp mbase ph entry sp draw L); try assumption.
  intros a Ha. apply find_segment_high; lia.
Qed.

Fixpoint str_ptrs (base : Z) (strs : list (list byte)) : list Z :=
  match strs with
  | [] => []
  | s :: rest => base :: str_ptrs (base + Z.of_nat (length s) + 1)%Z rest
  end.

Lemma str_ptrs_length : forall strs base, length (str_ptrs base strs) = length strs.
Proof. induction strs; intros; cbn; [reflexivity|]. now rewrite IHstrs. Qed.

Lemma total_arg_bytes_cons : forall s0 strs, total_arg_bytes (s0 :: strs) = (Z.of_nat (length s0) + 1 + total_arg_bytes strs)%Z.
Proof. reflexivity. Qed.
Lemma total_arg_bytes_nil : total_arg_bytes [] = 0%Z.
Proof. reflexivity. Qed.

Lemma total_arg_bytes_nonneg : forall strs, (0 <= total_arg_bytes strs)%Z.
Proof. induction strs; [rewrite total_arg_bytes_nil | rewrite total_arg_bytes_cons]; lia. Qed.

Lemma flatten_strings_length : forall strs, Z.of_nat (length (flatten_strings strs)) = total_arg_bytes strs.
Proof.
  induction strs as [|s0 strs IH]; [reflexivity|]. rewrite total_arg_bytes_cons. unfold flatten_strings in *. cbn [flat_map].
  rewrite app_length, app_length. cbn [length]. lia.
Qed.

Lemma string_addrs_eq : forall strs base,
  string_addrs (Z_to_bv 64 base) strs = (map (Z_to_bv 64) (str_ptrs base strs), Z_to_bv 64 (base + total_arg_bytes strs)%Z).
Proof.
  induction strs as [|s0 strs IH]; intros base; cbn [string_addrs str_ptrs map].
  - rewrite total_arg_bytes_nil, Z.add_0_r. reflexivity.
  - unfold len_word. rewrite !lit_add_lit.
    change (Z_to_bv 64 (base + Z.of_nat (length s0))) with (wa (base + Z.of_nat (length s0))). rewrite wa_succ. unfold wa.
    rewrite IH. cbn [fst snd]. f_equal. f_equal. rewrite total_arg_bytes_cons. lia.
Qed.

Lemma str_ptrs_nth : forall strs base i s, nth_error strs i = Some s ->
  exists off, nth_error (str_ptrs base strs) i = Some (base + off)%Z /\
    (0 <= off)%Z /\ (off + Z.of_nat (length s) + 1 <= total_arg_bytes strs)%Z /\
    firstn (length s + 1) (skipn (Z.to_nat off) (flatten_strings strs)) = s ++ [Z_to_bv 8 0].
Proof.
  induction strs as [|s0 strs IH]; intros base [|i] s Hn; cbn in Hn; try discriminate.
  - injection Hn as ->. exists 0%Z. cbn [str_ptrs nth_error]. rewrite Z.add_0_r. split; [reflexivity|].
    split; [lia|]. split. { rewrite total_arg_bytes_cons. pose proof (total_arg_bytes_nonneg strs). lia. }
    unfold flatten_strings. change (Z.to_nat 0) with 0%nat. rewrite skipn_O. cbn [flat_map].
    rewrite firstn_app. rewrite (@firstn_all2 _ (length s + 1) (s ++ [Z_to_bv 8 0])) by (rewrite app_length; cbn; lia).
    rewrite app_length. cbn [length]. replace (length s + 1 - (length s + 1))%nat with 0%nat by lia. cbn [firstn]. apply app_nil_r.
  - destruct (IH (base + Z.of_nat (length s0) + 1)%Z i s Hn) as (off & Hp & Ho & Ht & Hf).
    exists (Z.of_nat (length s0) + 1 + off)%Z. cbn [str_ptrs nth_error].
    split. { rewrite Hp. f_equal. lia. } split; [lia|]. split. { rewrite total_arg_bytes_cons. lia. }
    unfold flatten_strings. cbn [flat_map]. rewrite skipn_app, app_length. cbn [length].
    replace (Z.to_nat (Z.of_nat (length s0) + 1 + off) - (length s0 + 1))%nat with (Z.to_nat off) by lia.
    rewrite skipn_all2 by (rewrite app_length; cbn; lia). cbn [app]. exact Hf.
Qed.

Lemma str_ptrs_bounds : forall strs base i p, nth_error (str_ptrs base strs) i = Some p ->
  (base <= p /\ p < base + total_arg_bytes strs)%Z.
Proof.
  induction strs as [|s0 strs IH]; intros base [|i] p Hn; cbn in Hn; try discriminate.
  - injection Hn as <-. rewrite total_arg_bytes_cons. pose proof (total_arg_bytes_nonneg strs). lia.
  - apply IH in Hn. rewrite total_arg_bytes_cons. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The layout of [StackLayout.build_stack_bytes], as offsets from [sp] and     *)
(* from the stack VMA's end [top]: argc, the argv pointers, NULL, the envp     *)
(* pointers, NULL, the auxv, the odd-item gap, the sixteen AT_RANDOM bytes,     *)
(* the [arch_align_stack] pad, the argv/envp strings, the exec name and its    *)
(* NUL, and the eight-byte slot under [top].                                   *)
(* ------------------------------------------------------------------------- *)

Definition argc (argv : list (list byte)) : Z := Z.of_nat (length argv).
Definition envc (envp : list (list byte)) : Z := Z.of_nat (length envp).

Definition lsb (argv envp : list (list byte)) (execfn : list byte) : Z :=
  Z.of_nat (launch_string_bytes argv envp execfn).

Definition str_base (top : word) (argv envp : list (list byte)) (execfn : list byte) : Z :=
  (bv_unsigned top - 8 - lsb argv envp execfn)%Z.
Definition env_base (top : word) (argv envp : list (list byte)) (execfn : list byte) : Z :=
  (str_base top argv envp execfn + total_arg_bytes argv)%Z.
Definition xfn_base (top : word) (argv envp : list (list byte)) (execfn : list byte) : Z :=
  (env_base top argv envp execfn + total_arg_bytes envp)%Z.

Definition argv_ptrs (top : word) (argv envp : list (list byte)) (execfn : list byte) : list word :=
  map (Z_to_bv 64) (str_ptrs (str_base top argv envp execfn) argv).
Definition envp_ptrs (top : word) (argv envp : list (list byte)) (execfn : list byte) : list word :=
  map (Z_to_bv 64) (str_ptrs (env_base top argv envp execfn) envp).

Definition head_len (rseq : bool) (argv envp : list (list byte)) : Z :=
  Z.of_nat (block_head_size rseq argv envp).
Definition rnd_addr (rseq : bool) (sp : word) (argv envp : list (list byte)) : Z :=
  (bv_unsigned sp + head_len rseq argv envp - 16)%Z.
Definition envp_addr (sp : word) (argv : list (list byte)) : Z := (bv_unsigned sp + 8 * (argc argv + 2))%Z.
Definition auxv_addr (sp : word) (argv envp : list (list byte)) : Z := (bv_unsigned sp + 8 * (argc argv + envc envp + 3))%Z.
Definition gap_len (argv envp : list (list byte)) : nat := (8 * (block_items argv envp mod 2))%nat.

Definition auxv_words (la : LaunchAuxv) (ph : PhdrInfo) (entry sp top : word) (argv envp : list (list byte))
    (execfn : list byte) (uid gid hw : word) : list word :=
  flat_map (fun e : word * word => [fst e; snd e])
    (auxv_entries la ph entry uid gid hw (Z_to_bv 64 (rnd_addr (la_rseq la) sp argv envp))
                  (Z_to_bv 64 (xfn_base top argv envp execfn))).

(* What the launch conjunct of [Run.valid_entry_va] guarantees about the
   block: the pad [arch_align_stack] left is not clamped, so the block runs
   exactly from [sp] to [top]. *)
Definition geom_ok (rseq : bool) (sp top : word) (argv envp : list (list byte)) (execfn : list byte) : Prop :=
  (bv_unsigned sp + head_len rseq argv envp + lsb argv envp execfn + 8 <= bv_unsigned top)%Z.

(* The facts about a launch the start-up and [main] read off the block: the
   block's geometry and the stack VMA's end inside the Sv48 window.  The
   auxv's length stays symbolic in [la_rseq la]: no kernel build is pinned. *)
Definition launch_ok (la : LaunchAuxv) (sp top : word) (argv envp : list (list byte)) (execfn : list byte) : Prop :=
  geom_ok (la_rseq la) sp top argv envp execfn /\ (bv_unsigned top <= sp_window_hi)%Z.

Lemma lsb_eq : forall argv envp execfn,
  lsb argv envp execfn = (total_arg_bytes argv + total_arg_bytes envp + Z.of_nat (length execfn) + 1)%Z.
Proof.
  intros argv envp execfn. pose proof (flatten_strings_length argv). pose proof (flatten_strings_length envp).
  unfold lsb, launch_string_bytes. lia.
Qed.

Lemma xfn_base_eq : forall top argv envp execfn,
  xfn_base top argv envp execfn = (bv_unsigned top - 9 - Z.of_nat (length execfn))%Z.
Proof. intros. unfold xfn_base, env_base, str_base. rewrite lsb_eq. lia. Qed.

Lemma lit_sub_wrap : forall (a : word) (k : Z), a - Z_to_bv 64 k = Z_to_bv 64 (bv_unsigned a - k).
Proof.
  intros a k. apply bv_eq. rewrite bv_sub_unsigned, !Z_to_bv_unsigned, !bv_wrap64_mod.
  apply Zminus_mod_idemp_r.
Qed.

Lemma string_base_addr_eq : forall top argv envp execfn,
  string_base_addr top argv envp execfn = Z_to_bv 64 (str_base top argv envp execfn).
Proof.
  intros. unfold string_base_addr, nat_to_word. rewrite lit_sub_wrap. f_equal. unfold str_base, lsb. lia.
Qed.

Lemma at_execfn_ptr_eq : forall top argv envp execfn,
  at_execfn_ptr top execfn = Z_to_bv 64 (xfn_base top argv envp execfn).
Proof.
  intros. unfold at_execfn_ptr, nat_to_word. rewrite lit_sub_wrap, xfn_base_eq. f_equal. lia.
Qed.

Lemma at_random_ptr_eq : forall (sp : word) rseq argv envp,
  at_random_ptr sp rseq argv envp = Z_to_bv 64 (rnd_addr rseq sp argv envp).
Proof.
  intros. unfold at_random_ptr, rnd_addr, head_len, nat_to_word.
  assert (H16 : (16 <= block_head_size rseq argv envp)%nat) by (unfold block_head_size; cbv zeta; lia).
  rewrite <- (Z_to_bv_bv_unsigned sp) at 1. rewrite lit_add_lit. f_equal. lia.
Qed.

Lemma u64s_flat_pairs : forall es : list (word * word),
  u64s (flat_map (fun e : word * word => [fst e; snd e]) es)
  = flat_map (fun e : word * word => word_le8 (fst e) ++ word_le8 (snd e)) es.
Proof.
  induction es as [|e es IH]; [reflexivity|]. cbn [flat_map].
  rewrite u64s_app, IH. cbn [u64s]. rewrite ?app_nil_r.
  rewrite ?(word_le8_le8 (fst e)), ?(word_le8_le8 (snd e)).
  rewrite <- ?app_assoc. reflexivity.
Qed.

Lemma build_stack_bytes_eq : forall la ph entry (sp top : word) argv envp execfn (uid gid hw : word) draw,
  build_stack_bytes la ph entry sp top argv envp execfn uid gid hw draw =
  le8 (Z_to_bv 64 (argc argv)) ++ u64s (argv_ptrs top argv envp execfn) ++ le8 (Z_to_bv 64 0)
  ++ u64s (envp_ptrs top argv envp execfn) ++ le8 (Z_to_bv 64 0)
  ++ u64s (auxv_words la ph entry sp top argv envp execfn uid gid hw)
  ++ repeat (Z_to_bv 8 0) (gap_len argv envp) ++ at_random_bytes (ed_random draw)
  ++ repeat (Z_to_bv 8 0) (block_pad_len (la_rseq la) sp top argv envp execfn)
  ++ flatten_strings argv ++ flatten_strings envp ++ execfn ++ [Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 8.
Proof.
  intros. unfold build_stack_bytes. cbv zeta.
  rewrite string_base_addr_eq, string_addrs_eq. cbv beta iota.
  rewrite string_addrs_eq. cbv beta iota.
  rewrite (at_random_ptr_eq sp (la_rseq la) argv envp), (at_execfn_ptr_eq top argv envp execfn).
  unfold auxv_bytes, build_auxv, auxv_words. rewrite <- u64s_flat_pairs.
  rewrite !word_le8_le8, !flat_map_word_le8.
  rewrite <- !app_assoc. reflexivity.
Qed.

Lemma length_bsb : forall la ph entry (sp top : word) argv envp execfn (uid gid hw : word) draw,
  Z.of_nat (length (build_stack_bytes la ph entry sp top argv envp execfn uid gid hw draw))
  = (head_len (la_rseq la) argv envp + Z.of_nat (block_pad_len (la_rseq la) sp top argv envp execfn)
     + lsb argv envp execfn + 8)%Z.
Proof. intros. rewrite length_build_stack_bytes. unfold head_len, lsb. lia. Qed.

Lemma pad_len_eq : forall rseq (sp top : word) argv envp execfn,
  geom_ok rseq sp top argv envp execfn ->
  Z.of_nat (block_pad_len rseq sp top argv envp execfn)
  = (bv_unsigned top - 8 - lsb argv envp execfn - bv_unsigned sp - head_len rseq argv envp)%Z.
Proof.
  intros rseq sp top argv envp execfn G. unfold geom_ok in G. unfold block_pad_len. unfold lsb, head_len in *.
  rewrite Z2Nat.id by lia. lia.
Qed.

Lemma head_len_eq : forall rseq argv envp,
  head_len rseq argv envp
  = (8 * (argc argv + envc envp + 3) + 16 * Z.of_nat (auxv_count rseq) + Z.of_nat (gap_len argv envp) + 16)%Z.
Proof.
  intros. unfold head_len, block_head_size, gap_len, block_items, auxv_size, argc, envc. cbv zeta.
  remember ((length argv + length envp + 3) mod 2)%nat as q. lia.
Qed.

Lemma head_len_ge : forall rseq argv envp,
  (8 * (argc argv + envc envp + 3) + Z.of_nat (auxv_size rseq) + 16 <= head_len rseq argv envp)%Z.
Proof.
  intros. rewrite head_len_eq. unfold gap_len, auxv_size.
  pose proof (Nat.mod_upper_bound (block_items argv envp) 2 ltac:(lia)). lia.
Qed.

Lemma auxv_words_length : forall la ph entry sp top argv envp execfn uid gid hw,
  length (auxv_words la ph entry sp top argv envp execfn uid gid hw) = (2 * auxv_count (la_rseq la))%nat.
Proof. intros. unfold auxv_words, auxv_entries. destruct (la_rseq la); reflexivity. Qed.

Lemma argv_ptrs_length : forall top argv envp execfn, length (argv_ptrs top argv envp execfn) = length argv.
Proof. intros. unfold argv_ptrs. rewrite map_length. apply str_ptrs_length. Qed.
Lemma envp_ptrs_length : forall top argv envp execfn, length (envp_ptrs top argv envp execfn) = length envp.
Proof. intros. unfold envp_ptrs. rewrite map_length. apply str_ptrs_length. Qed.

Lemma img_length : forall la ph entry (sp top : word) argv envp execfn (uid gid hw : word) draw,
  geom_ok (la_rseq la) sp top argv envp execfn ->
  Z.of_nat (length (build_stack_bytes la ph entry sp top argv envp execfn uid gid hw draw))
  = (bv_unsigned top - bv_unsigned sp)%Z.
Proof. intros la ph entry sp top argv envp execfn uid gid hw draw G. rewrite length_bsb, (pad_len_eq _ _ _ _ _ _ G). lia. Qed.

Lemma str_base_ge : forall rseq (sp top : word) argv envp execfn,
  geom_ok rseq sp top argv envp execfn ->
  (bv_unsigned sp + head_len rseq argv envp <= str_base top argv envp execfn)%Z.
Proof. intros rseq sp top argv envp execfn G. unfold geom_ok in G. unfold str_base. lia. Qed.

Lemma envp_ptrs_nz : forall rseq (sp top : word) argv envp execfn,
  geom_ok rseq sp top argv envp execfn ->
  Forall (fun w : word => bv_unsigned w <> 0%Z) (envp_ptrs top argv envp execfn).
Proof.
  intros rseq sp top argv envp execfn G.
  apply Forall_forall. intros w Hw. apply In_nth_error in Hw. destruct Hw as [i Hi].
  unfold envp_ptrs in Hi. rewrite nth_error_map in Hi.
  destruct (nth_error (str_ptrs (env_base top argv envp execfn) envp) i) as [q|] eqn:E; [|discriminate].
  cbn in Hi. injection Hi as <-.
  apply str_ptrs_bounds in E.
  pose proof (str_base_ge _ _ _ _ _ _ G) as SB. pose proof (head_len_ge rseq argv envp) as HG.
  pose proof (lsb_eq argv envp execfn) as LE. pose proof (total_arg_bytes_nonneg argv) as TA.
  pose proof (bv_unsigned_in_range 64 top) as RT. unfold bv_modulus in RT. cbn in RT.
  pose proof (bv_unsigned_in_range 64 sp) as RS. unfold bv_modulus in RS. cbn in RS.
  unfold env_base, str_base, argc, envc in *.
  rewrite unsigned_lit by lia. lia.
Qed.

(* Reading the block back out of a memory that holds it at [sp]. *)
Section Pieces.
  Variables (la : LaunchAuxv) (ph : PhdrInfo) (entry sp top : word) (argv envp : list (list byte))
            (execfn : list byte) (uid gid hw : word) (draw : EntryDraw) (m : word -> option byte).
  Notation img := (build_stack_bytes la ph entry sp top argv envp execfn uid gid hw draw).
  Notation usp := (bv_unsigned sp).
  Notation AP := (argv_ptrs top argv envp execfn).
  Notation EP := (envp_ptrs top argv envp execfn).
  Notation AW := (auxv_words la ph entry sp top argv envp execfn uid gid hw).
  Hypothesis IMG : bytes_at segs m usp img.
  Hypothesis GEOM : geom_ok (la_rseq la) sp top argv envp execfn.

  Lemma img_pieces :
    bytes_at segs m usp (le8 (Z_to_bv 64 (argc argv))) /\
    bytes_at segs m (usp + 8) (u64s (AP ++ [Z_to_bv 64 0])) /\
    bytes_at segs m (envp_addr sp argv) (u64s EP ++ le8 (Z_to_bv 64 0) ++ u64s AW) /\
    bytes_at segs m (auxv_addr sp argv envp) (u64s AW) /\
    bytes_at segs m (rnd_addr (la_rseq la) sp argv envp) (at_random_bytes (ed_random draw)) /\
    bytes_at segs m (str_base top argv envp execfn) (flatten_strings argv) /\
    bytes_at segs m (env_base top argv envp execfn) (flatten_strings envp) /\
    bytes_at segs m (xfn_base top argv envp execfn) (execfn ++ [Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 8).
  Proof.
    pose proof IMG as B. rewrite build_stack_bytes_eq in B.
    pose proof (flatten_strings_length argv) as L1. pose proof (flatten_strings_length envp) as L2.
    pose proof (pad_len_eq _ _ _ _ _ _ GEOM) as PL.
    pose proof (head_len_eq (la_rseq la) argv envp) as HL.
    pose proof (auxv_words_length la ph entry sp top argv envp execfn uid gid hw) as AL.
    apply bytes_at_app in B. destruct B as [B0 B]. rewrite length_le8 in B.
    apply bytes_at_app in B. destruct B as [B1 B]. rewrite u64s_length, argv_ptrs_length in B.
    apply bytes_at_app in B. destruct B as [B2 B]. rewrite length_le8 in B.
    apply bytes_at_app in B. destruct B as [B3 B]. rewrite u64s_length, envp_ptrs_length in B.
    apply bytes_at_app in B. destruct B as [B4 B]. rewrite length_le8 in B.
    apply bytes_at_app in B. destruct B as [B5 B]. rewrite u64s_length, AL in B.
    apply bytes_at_app in B. destruct B as [B6 B]. rewrite repeat_length in B.
    apply bytes_at_app in B. destruct B as [B7 B]. rewrite length_at_random_bytes in B.
    apply bytes_at_app in B. destruct B as [B8 B]. rewrite repeat_length in B.
    apply bytes_at_app in B. destruct B as [B9 B].
    apply bytes_at_app in B. destruct B as [B10 B].
    unfold envp_addr, auxv_addr, rnd_addr, xfn_base, env_base, str_base, argc, envc in *.
    repeat match goal with |- _ /\ _ => split end.
    - exact B0.
    - rewrite u64s_app. cbn [u64s]. rewrite app_nil_r. apply (proj2 (bytes_at_app segs m _ _ _)). split; [exact B1|].
      rewrite u64s_length, argv_ptrs_length. apply (bytes_at_eqa _ _ _ _ B2). lia.
    - apply (proj2 (bytes_at_app segs m _ _ _)). split; [apply (bytes_at_eqa _ _ _ _ B3); lia|].
      rewrite u64s_length, envp_ptrs_length. apply (proj2 (bytes_at_app segs m _ _ _)).
      split; [apply (bytes_at_eqa _ _ _ _ B4); lia|].
      rewrite length_le8. apply (bytes_at_eqa _ _ _ _ B5). lia.
    - apply (bytes_at_eqa _ _ _ _ B5). lia.
    - apply (bytes_at_eqa _ _ _ _ B7). lia.
    - apply (bytes_at_eqa _ _ _ _ B9). lia.
    - apply (bytes_at_eqa _ _ _ _ B10). lia.
    - apply (bytes_at_eqa _ _ _ _ B). lia.
  Qed.

  Lemma img_argv_string : forall i s, nth_error argv i = Some s ->
    exists p, nth_error AP i = Some (Z_to_bv 64 p) /\ (str_base top argv envp execfn <= p)%Z /\
      (p + Z.of_nat (length s) + 1 <= env_base top argv envp execfn)%Z /\ bytes_at segs m p (s ++ [Z_to_bv 8 0]).
  Proof.
    intros i s Hn. destruct (str_ptrs_nth argv (str_base top argv envp execfn) i s Hn) as (off & Hp & Ho & Ht & Hf).
    exists (str_base top argv envp execfn + off)%Z. split. { unfold argv_ptrs. rewrite nth_error_map, Hp. reflexivity. }
    split; [lia|]. split. { unfold env_base. lia. }
    destruct img_pieces as (_ & _ & _ & _ & _ & B6 & _).
    pose proof (flatten_strings_length argv).
    pose proof (bytes_at_slice m (str_base top argv envp execfn) (flatten_strings argv) (Z.to_nat off) (length s + 1) B6 ltac:(lia)) as B.
    rewrite Hf in B. replace (str_base top argv envp execfn + Z.of_nat (Z.to_nat off))%Z with (str_base top argv envp execfn + off)%Z in B by lia.
    exact B.
  Qed.

  (* An argv string with the bytes after its NUL up to the next 8-byte
     boundary: the strings sit under the eight-byte slot below [top], so
     those bytes are always inside the block. *)
  Lemma img_argv_cstring : forall i s, nth_error argv i = Some s ->
    exists p slack, nth_error AP i = Some (Z_to_bv 64 p) /\ (str_base top argv envp execfn <= p)%Z /\
      (p + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= usp + Z.of_nat (length img))%Z /\
      bytes_at segs m p (s ++ Z_to_bv 8 0 :: slack) /\
      ((- (p + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack))%Z.
  Proof.
    ltac2:(KReplay.run1z (kr_t_InitMem ()) [] "#'iup%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10g000OS11g000oS12g001RS13g0020S14Q!s%$g002US15O1O1S16O1S17O1S18O1S19O1S1:g003:S1;g003TS1<Q1:O1g0046S1=Q1:p,4argvf1O3g004TS1>Q1:f0O2!s7$56!sG&g006]p,3top!s8&p,4envpp,6execfnO4S1?f2f1f0O5g008@S1@g008ZS1AQ1Ag0098S1BQ1;Q1<Q1AO1Q1=!s?&SQ1?!s~&O2S1Cf3O3Q1>!sD%;6S1DQ1?!td$2S1EO3Q1Bg00;SS1Fg00;oS1Gf0O2S1HQ1BQ1FQ1DQ1Df0g00<MS1Ig00<mS1JQ19f!sj$KO1O2g00=MS1LQ!va$!s5$kS1M!tW'1O2!t{$:g00>gS1NQ19g00?FS1OQ1Kg00?]S1Pg00@<S1Q!si&@[S1R!sP%A9S1Sf0!w7$AYS1T!t$,3S1U!w$$B]S1V!te$g00C:S1W!sb%CZS1XQ18Q1GO2S1Yg00D@S1ZQ19!se%[O3O3O2O2O2i203offpB0120O2Q1@Q!w9$Q!w46Q1Cf4O3Q!vd&Q!vP3Q1IQ!vF%3O2S1\!u|%!vA'Q!v<6Q!v7$Q1OQ1\Q1PQ!v$%Q1UO3Q!uQ%3Q!t|/!tu%!ts-@!sk$:!t|-2Q13Q!{L'Q!{;%]O1!{N%^O1S1_O1S1`!uI$_g00D`!zZDaf6!yj&_Q1XQ1^f1!ye%b!v#&FQ1?f1O2S1c!v1/Q1Df1!v4,5O2S1dO1S1e!v7/S1f!sJ,0O2O1S1gO2Q1Dg00FDS1hQ1^p,2spO2S1i!sR+g00Fnp,2lap,2php,5entry!sP$!uI@p,3uidp,3gidp,2hwp,4drawO<S1jO2S1kO1S1lO2S1mO2!|>%H4S1np,4segsp,1mf1!wg&5Q!z5$Q1Yf0O3S1oO3O4Q!|j$ILS1pg00IlS1qQ1fO1!uk$!wY$rO2Q1g!xD%!zF%15slack!xQ$1O2i221p!s3$2O2f0!zQ>6!zQ@e!zBNd!zB95!zB0!tU;7!#3}&!tJ$!x}$O2!y6,G!y6%s!tn0!y3-6O2S1t!|APt!t}/R!s<$Sf1O1Q!#34/!u=+6!u=-!|Q=!|#&Q1af:O3Q!{I+!{??9O2S1uO1S1v!{?1w!xR$Q!y]&Q!yX99Q!yK+Q1pQ1qQ1wO1Q!y94!y0'!y'/!wN69!wN23!wN34!t[&!wK'4Q!u,1!w<Bu!w<74!w<<9!w<0!tR'5!tR25!vk,:O2S1x!xwPx!ta75!ta<:!ta+!xuH>!xuK=O2S1yO1S1z!xu1{!xuG=!xu5{!xuK!vr$7O2S1|!vu08Q!tY1!vfBy!vf78!vf<=!vf-!tC-9!v0,>O2S1}!x:P}!tR79!tR<>!tR&!x8HB!x8KAO2S1~!u-1S20!x5GA!x5420!x5N!tX$;!tX,@O2!v]P~!v]7<!v]<A!v]&g00JI!#<:np,4GEOMO=!tp$AQ1lg00KnS21Q!#=f%3topO2S22Q1i!#GY%LK!tr+!s]'!u~&!u502S23O1S24!v&03g00N<!tu:O3!sw%g00O]!sJ<S25!x}+!t&/!s2%envp!vv%!tc&!s`,2S26O1S27!wp/!t`$Q;g00RaS28!v|$O1!vqG!vY%7!y#'ig00S]Q!si-!s^/O3S29O2Q1?O2g00U@!sO=!yx+g00VfS2:Q1r!s7+WCS2;!ui+g00Xb!uk0Lg00ZAS2<!uU%1S2=!#7z$Ig00Zf!tD,O1S2>O1S2?!v+&]O1S2@O2Q29!tq$[d!t#+!#4i$!v~3DQ1?fCO2!#:c&!#H&/I!{x5A!|x%f!|w,Ag00]US2AQ1q!#>Q$rg00^<S2B!s{,!x8,fK!s{3S2C!|l&Af1Q2CO3S2DeQ2DQ!sh,?fGO2S2E!sO+3Q2EO3S2FeQ2Fg00^VS2GQ!zk%H!ua&24O2S2IQ2GQ!yJ%J!s?'7O2S2K!s?$!v]$L!s?'?O2S2MQ2G!t{$!#Q-&O2S2NO1S2O!vc'IQ!s7%PO2S2Q!sV/!vy$2S2RO1S2S!sV-!s7$TO2S2U!sV'9fRO2S2V!wc,IQ2V!v<$2GQ1kO1S2W!sA'lO2S2XQ1Zg00_;S2YO1Q11Q2Y!yX$_gS2ZQ1A!s3$`ES2[!s3+cS2\g00aGS2]!s;'b2S2^g00bQS2_Q2_g00c1S2`g00cQS2a!xE%d<S2b!wI$!wD$cg00d_S2dQ!s<&rO2S2eO4g00eFS2fO7g00efQ!t6&Q2`O2S2gg00fHf0f2Q2Bg00g:S2hg00gZS2i!x?%!s6$h:f0f2O2Q2iO3dg00hf!tJ%f1O3O4S2ji234__ffpB2123i248__varmap!s8$4i255__wit!s5$5g00iES2k!v]$!tz$lf0i267__arith!sL$6i275cstr5!s5$7i28!s5$4!s5$8i29!s5$3!s5$9i2:!s5$2!s5$:i2;!s5$1!s5$;i2<!s5$0!s5$<i2=4cstr!s4$=i2>5heq_!tz%>i2?!s5$e!s5$?!#;p%HQ2kf0!t|$!}v$iaS2m!xp$iQ1DQ21!s%$2!}1%25O2S2n!|%%oO2!#<Q-Q2o!}%,LO2O1S2p!}+1q!#;{&q!~&&O!#<_%2HQ2IQ2JQ2KQ2LQ2MQ2OQ2QQ2SQ!zz/QO2S2rO1S2s!z}-!s7$tO2S2uQ2WQ2Xg00j<S2vQ1q!tl-nfNO!~s-S!~s3O1S2w!w|&x!}T'w!uZ&!x='y!s4'p!t'3P!t'/UO2S2zO1S2{!t11!sm&|O2S2}pB1000!s+%S2~!#@q&!s%5WQ2Yg00jmS30g00kYS31!|>%lBS3!#5h%lk!|0+33g00mTS34!s9$P!s%4QO1O1S35O1S36O1S37O1S38O1S39O2S3:O3S3;Q!t4$Q!t/$Q33Q!su%38O2S3<O3!sE'!s<%7O2S3=!s:16O2S3>!s:15O2S3?!s:0!#@c'S3@!s9'QO2S3AO3S3BO3S3CO3S3DO3S3E!#@`%n=S3FO2Q1ZQ2YO1O3!#4I,niS3G!t-$!s+-!#4[%f4g00oGS3HQ1Af!tp$IO4f2!sL28Q!sG%!uc$JO4O4f1!su8!sO'!uv$KO4f3!sM'!s=$!ue$Lf8!sV'O4O4O4Q!#6'+oeS3M!#4n+^Q2_!s%$`Q2\!s=9a!tM$cg010IS3Ng0110S3O!s<$<Q14Q!#=\+3P!vu%QO4Q!#6'$11SS3RQ2_O1Q!tFYQ3NQ!t<%14Q3PO1S3SO2S3T!t2&Q!t,n2<!uC/U!uC%V!t7fg0125S3W!wo$W!s7&XS3X!tS$eQ!s@-Q3TQ3QO3!#9y%2=O2S3YO3O3Q3V!s=,@O2S3ZO3!u6,!u3&4!u6+[O1S3\O2S3]!vJg!tl&!vJ%!y~$^Q3]!tP$g013;S3_!sG$_!sM-!t[&2S3`Q2eO3!ty,!s>'aO3S3b!x:t!|w$c!s}&S3d!t$+!uYA^!si$!u_%bQ3cO3!si&O8!s$,Q2gQ2j!#=9$!#=,$!#<|$i2@4__x1pB012@i2A4__x!#NR$Ai2B4__x3!s4$Bi2C4__x4!s4$Ci2D4__x5!s4$Di2E4__x6!s4$Ei2F4__x7!s4$Fi2G4__x8!s4$!~T$!s%9FQ1G!#3r$eQ3e!s6&9O2S3f!#<1+!#I$,f8!sD%g!z,$O2f:O2!yy$f7!#<c&f4f8O2!#=6$f5Q1rO2f6!#<@$!t+$8!s0$f6!#=['f7!sK%8O2f9!#Q[$!#9u+!s+>12@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$Gf0Q2?Q2TQ2PQ29fPQ25Q22Q1if4f5f6f>f?fHO>!#A>&H6__sat6!s6$H!#AE$!#A<$!#A3$!#A&$!#@y$!#@p$!#@h$!#>oBsQ!#>J&Q2xQ2~p-0!wc=!#<R+Q30!#:7&:!s/'<!s/'!#:z%g013^S3h!s1%4G!s-&h!|O+iQ3>O3S3j!s_'h!s+$iQ3?O3S3kQ3BO3!s$'Q!#:b8Q!#:]43Jf4!#9;+!#:N'!#9\$!yC$lf6!#9\-!#:N+L!#:21:O2S3mf7!#:28!~J_!#5-Ig015FS3n!sB;jS3o!sB7f<O6S3p!#3:AO!s+$[O2S3qQ2dQ2e!#3:&!#::o!#7u$rO2S3s!#7ug`g016NS3t!#9t0!#84-7O2S3uQ3sO3!#89$!#M,%!#H1'3v!#5x'!t[a!vc%UO2S3wQ3t!#9<&^!s@'PO2S3x!t;j!u_/aQ3cO3S3yQ3v!#<<%u!t33!stM!s+/!#;T-^!#;D%`O3Q3aO3!tC$!t@&q!tE&!s\%xQ3w!#9lO!#9d$!#9\$!#9T$!#9L$!#9D$!#9<$!#94$!#9+$i2I4__x9!s4$Ii2J5__x10!s5$Ji2K4__p!#:a$K!#4uD3fQ1Bf;Q2k!#8b%!#8^'!~S$z!#Wr%4!#L%'f:f;O2f<!#Km/!#_6%f:Q21f4f9!s9%!#cG&7!#9R$!sT'!sb%!#On,!#9g'6!#9g$7!#9k+!s\-:O2Q1Df;f<O2S3{!#:,x!s+$I!s+$J!s+$Kf0Q2}Q27!#]+-!#aD0lQ1iQ2|Q2{!#:]&f7f9f=f@fBfDOA!#:Z$!#:PRO4!#h`&iQ!#\C$!#S@-EQ!#S113|!#Pq%3|!#S10O2e!so+f3!#>K'2f1!sG+g0175S3}!y+'!#jQ<P!#jQJOO2O1S3~!tr04!#jQGO!#jQ34!#jQEf4Q3}!u-<OO!$$?05O2O2S41O!$$?,!#t31!#t61N!uG$42!uG13!uG?5!uG&N!uG53!#U/&44!uJ6!#l/&Sf2O1!#k~'Q21f3!#j<$1S45Q1jO3S46O3S47Q2m!ui3N!ui24!ui%8O3S49!ul,4O2S4:!uo34!uo,M!#d:34!#nO+Q47O2S4<O1S4=!v#<4!v#&M!$%S'Q47O3!v22;!xS'4=!v'%S4>!zZ%OS4?Q1`g017mS4!#r8$!uM&O1S4A!#{4+NO3S4BO4!v$$;Q1`f0Q41O3i2L1o!v{$LQ4?!#{l+!#{_,H!|@%!s@'!vk$!t:+4Af0O4!sq$!sl&2B!sG$8O2Q4BfDO6!$/h&18Q!s[+Q1CO4fNO3g018m!sr,NQ1CO5O6Q49eQ2mQ4:Q4>!#gq&pQ1qf!y7,!#hG+2Q4CO3S4DeS4EQ4!#hJ-!s%%?fIO2Q!zb3F!sg+4Q4FO3S4GeQ4G!#_%JTO2S4H!#f}-4H!y#$!#GT%vQ1q!#sY$!}W$!sK%!s8$O2Q!#^=0f>!#4I'!#7J-!#3}&!#FR$!#FP2H!uq$O2S4If1!#EW+!#ESf`!#Pl&4J!#PlU^Q3`O3S4K!#>%'!#=wF!uc'sQ1Ff1Q1Df1!uT%L!v3-!#:Q'f0fSQ1?fKO3!#9<X!s+$?i2M5heq_k!s5$M!{i$0g019OS4M!#3n'!~/%6O2S4NO2Q1!$,#$0f0Q1Sf3O!|U$N1n!u>$N!sj,fS4OQ1kQ45!s[-Q!s~%3O1f0O2!sg+!sb'!z}-43!z^/3O3S4PeQ4P!#ph/JO2S4Q!sO+6Q4QO3S4ReQ4Rg01:=S4S!tG05O1Q!te%!#67$6Q1iO2S4TO1S4UO2S4VO2S4W!sR&!#x_+1:hS4Xg01;ES4Y!$,s%S4ZQ!s3$Q21Q1l!s2&4!|%$[!#4Y$\O2S4]Q4Z!~K$;bS4^!v'$A!te%O!#;b$;!#3d%0!vZ%<G!s9%Q1I!#tE$If0!t[+0f1f0!st$<d!s1$2O3i2O1y!vc$Oi2P1x!s1$PS4_Q4WQ4]g01=GS4`!t/%!tN'A!uO%=m!tQ$!s%$!uX$>!vH,Zg01?0S4!{L$!s],SQ1Af!#E/$P!s`$A!uq%f0!#:I%PS4bg01?US4cf5f5!w{%f5O2O<S4dQ4VQ4\Q!t_:@B!t_,!s=%!w&'!ue&2i2Q1m!t7$Q!yP%g01@b!xD$l!y6'lO2S4eQ4UQ4[Q!u7C4bQ4cQ4TQ4T!z='TO2O<OBOB!v',Q4dO<!#5vD2z!#5l'2{!#5g&g01AIS4fQ1Gf<O2g01AkS4gQ1BQ2k!s;&!xc&!vi%<O2S4hf<!$/_+f<Q1G!sL,hQ1G!$5G%!sX%=O2!s?$f!vK&?!{B&iO2Q!t8-Q4i!t91!s7$S4jQ4i!$0t,4i!t<0j!t<2Q21f@!#?\$!tD0Q1lf0O2S4k!tD3k!tD3kO2S4lQ4k!tD/k!tD0l!tD5Q1l!$>3$!yC%BEf4f0!t:-!s5&!sg&X!s5%S4mf4!vh-0!$:=$!sJ%mf0!t2'Xf5!#F~$A!#:_%E!#:_3E!#:_6G!#=,'n!#KF1-!s%&!z8'!s%P!#\91!#q;:!s%$39O1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO2S4w!sz04sO2S4x!#q]84!uN$yO3S4z!sH:qO2S4{!#r#14pO2S4|!#]S3!sC%oO2S4}O3S4~!sH4:O3S5!ul+!#rU'?Q3@O3O3S51!#^6+O3S52!#^=%S53!vR&!s/+!v[54vO1S54O2S55Q!sa-6!sa'6!sa<54O1S57O2S58!sB&!vg3uO2S59Q3=!#_|,S5:!t&':!t&4!uk'58O3S5;!s=34wO3S5<!t31tO2S5=Q3A!uu%>!#a4'!t&1!ts6!t<+=O3!sf&!sc:!uk,7O1S5?O2S5@!t#'5!s/'<!sp$!sk<!uF+55Q5>!t:=!te+@O3S5A!s=45!yq+!uA+5!#xp'!v#%S5!#d;'!uFB?!}w$!sl&@!u|&!sZ/!xy5!yn5!s/,!yE45A!sz$!v/<!sB'S5C!sj'C!y63!tH0!#fR&!s$Q!#g$>!s+%m!#fe-S5Df4!#H&/>O2S5EfA!#g1/2!si1!sO$<O2S5F!sO/f5!sG0@O2!#zV2f!tf8!sT$;O2S5G!su0!sG1?O2!#hA-S5H!#{s-!sO-=O2S5I!sp>AO2f9!tg1!#J`Cg01BgS5J!#J,7!#hX8!#f,BQ2d!#v=+3\O1O2S5!#J]&!#K@Dt!#Kx,5LO7!tTX5K!#Li/!tDG!tq+!#j/F!vOn2c!vO$!#eV$x!#jf,!vX&MO3S5N!u?H5K!u?$N!#lF,!vZWNQ3NQ2c!tAN!sS+!vZu!#oX9CO6S5O!tjBM!#kh,!vu+r!vu%PQ3uO3S5Q!vKbQ!vKOM!vK~!z#K!$+r,16O1S5R!v/%S!|:I`!yy$!sS'S5TO7S5U!x+RDO6!t5G!vH+S5VO7S5W!vNE!$%x,!#tzc]O2S5X!tQ+Y!t$l2<Q!$1'%5Z!t,+[!t,o17!t,%\!t,+]!#uNe2<Q!yD'!#7O$!#[i$VQ3a!#uHh5PQ!#x515^!#t1+S5_!uE+`!t6aS!t6$!wS+!~r&a!t,+b!y~D!{VPEO6S5c!w%B!uf%PQ5SO3S5d!#_j,uQ!#yI,!#yKn!$7=65ZQ5XO3Q!$72%5\O3Q!$7#'!#6+&S5e!tTgu!$8P$3NQ!$9t'S5f!{oga!zM35L!#zC-!s$5!#zUj!s+$I!s+$Ji2R5__x1!#zE$Ri2S!s5$!#\C$Si2T!s5$!#ae$Ti2U!s5$!$6'$Ui2V!s5$!tO%Vi2W!s5$!$6,$Wi2X!s5$!$6-$X!s+$Ki2Y4__p!t,%Yi2Z4__p!t+%Z!#Th_!#W3'1f@!#Vg&f0f1!#W%,@!#Vg$!s@&@!#W$&!#Y$,21f5f@O2S5g!sP+AQ5g!#X},5g!#X},fAQ1GO3S5h!sq,fC!sB+21f?f7O2S5!#[,-5!#[,%!s[/!#]$%>!t#+4f>!sY&fE!s9'!#Z8+1|!#XZ$!#JP$jQ5j!s6&A!sg+DQ1Df?f:!#~Q,!#~C&E!#~q9EfHO3Q1BfN!#t0$fHfFO2Q1Df@f?!#rg$!#tI+!$:P-DfEO2!$:M&F!$:M&B!sU'fBfCO2fD!s6&G!w$%k!tD&?f@O3!$##I!s+Y!$#]`R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$K!s+$Y!s+$Z!$fu%ifH!um$fF!xc%!y~+G!#`X%f4f6Q4nfGfHfF!$</+1?Q29Q1iQ1l!#xO+aO2O1f\f8f2f3f5f7f9f;f<f=f>fAfBfCfDfJfKfTOS!#nb$i2[7__sat1!$U{$[i2\2z!#na$\i2]2H!s2%]i2^2z!#o#$^i2_2H!s2%_i2`2z!#oE$`i2a2H!s2%ai2b2z!#oi$bi2c2H!s2%c!s+$!$&3I!s-$!$>M$?!s+$MQ4Ng01CKQ19Q!#|E%O6Q4<g01Cl!#|v,46!s?$1!#m|$<!s=&O3!#op$!#oI%!s0$!#|:06Q!$%=15l!#lW&!#{w:6!$%A+!#{w&!#~Q'4O!#~Q05!#~Q%!u/%!s$%!#|E,5l!#c`'!tB&O!$#N&NQ!$Yn%DQ43!x^$!#q\$1S5mO!$$cE!ti43!ti24!ti1S5n!tl%S5oQ1FQ44Q5mO2S5pO2!#{C/4!#e<&5q!#3`'3Q5qO3S5reS5sQ5r!sW&5l!sH+5Q5lO3S5teS5uQ5t!#sG/KO2S5v!sR+7Q5vO3S5weS5xQ5wQ4S!wz08Q2t!wz1y!v?&6!v?%zO2S5{!vB&!s_$5y!#ke%6O2S5|O2S5}!sF%4^!#9#&FQ!#nM-F!s=%g01DNS5~Q1F!#o^%!#;\$O!sN%S60Q5{Q5}Q4`!#9{6D!sz0!s19D!sS&!v0$g01Dl!tI+EO!#yz$0O2O4!y/&!#p{%S61Q5yQ5y!w2'yO2Q5zQ5|Q4a!#r&-!#qz'!tK80!wO'!z>&!uM'2!vm&!sv'!#qnCf6f6!#sg%6O2O<S63O<S64OBQ1mQ1m!t6'mO2O<g01F3S65!}f&!#z{$!zh+6!zh27!|S22S66!x\'!#:G%Q1IQ66O1S67Q5|O3S68Q!#x2>4_Q66Q67!td&67O!ug+4b!s,$63O<f3O4S69Q68!$&P'!tt,7!tt28!tt5:O1S6;!#;$$!tp$:!zm$6<!$'eJXO2S6=O1S6>!sl-=!sl%?!$'k%!#t}$?O2S6@!#>y/?O!#rJ/!sI%Af?!#A6,?!#rG-6A!#?5'S6B!s[&@O2S6CQ!#qB'B!~]'6D!ta'!s;$!#qE4D!sP+E!#qE0S6F!#C^'!#Ca?!#gc1<!#ha23=O3S6GQ3CO!#h@;!s['6G!s8'?!#hy$6HO!$N04!#f0?!$ai'!s<'J!#e#0!#en2I!sE/!sQ2!$NL6!s+%K!s\=O!$0#C!#];g:!#X5Ca!#YD/!#\r<!t/:;O6S6I!t2G!#YA+6J!#PRc!#UT-4K!#TJ$6K!#UWgS!v/$P!srJ!vL;p!#SqG^Q5SO!$KZ-cQ3qO3S6L!#SqK!#_nY3N!#_%,6M!xM;=O6!$N\P6K!$N4%NQ!u;,!#RAxK!s+$Y!s+$Zi2d4__p!#Qq$d!#4BG!#O6$8!#@8%2f5!#NQ&9!s9'!#Oe$6N!#M2$!#@_%1DQ4L!#Mv57!%<q$Bf=!#M-%9!$Md$Df6f7!#Mv&BQ3f!#7s$!$F<-f6!#A:-f7O2Q3g!$MNE!#LiT!#L3/!s+$df0Q2kfC!$&t+if!$L4$fC!#LC,fCO2Q6EfDfC!$M_$!%&e-^O2O1S6OfEf3f>f?fAfB!$Me&i2e!$aA$!#JP$!$zA$`!s+$ai2f5cstr!#J}$!$|y$!#J}Gi2g3LS!#Ld$g!#K272mQ5oQ5pg01FZ!#H+3Q1ig01HFS6P!$Eu$Q!%/j,O2O1O4S6Q!s]6DQ1i!vH$g01IYS6RQ1V!$I>$Q1W!$Fk'!%$r$6SQ1ZQ1_!#ya%!sz$T!sz4g01Jm!%2|%!%+O%!#Ip$Q6Rg01LQ!%NeAO!$NM%Q6PQ6SO1!s]%N5!%7|gO;O1S6U!#Jl%6V!u47OZ!u4/!%3{+6UO4S6W!sY7Q>Q!%5o2!sc04g01Rag01Se!%Nb&1!v^%X!wZ6?!%8t/4S6Y!tB7Tc!vgB!sl%!%4<%4!sf4VF!sfDV!%8k-!w\&1[g01Wi!#O$%4p!#PG&O2S6ZO2S6[O2S6\O2S6]O2S6^O2S6_!#31$6QQ6_!#O}17!#O}%P!#O}55!#FE'4U!#Q\/f0!sr'BQ6TQ6^!s{2;!s{&T!s{69!#GB1:!#Re6f0!s~'BQ6VQ6]!t/2?!t/&X!t/6=!t/2>!t/;!s~%BQ6WQ6\!t/2C!t/&\!t/6A!t/2B!t/;!s~%BQ6XQ6[!t/2G!t/&`!t/6E!t/2F!t/;!s~%BQ6YQ6Z!t/2K!t/&d!t/6I!t/2J!t/;YQ6Zg01XHS6`!|'6Q1SfbO1Q1O!#7_%gO2!%'&,6af1!#Uv/M!#Im'b!#;G'LQ6bO3S6ceQ6c!$R8-fO!#8_+hO2S6dO!$W506e!sk+NQ6eO3S6feQ6f!#V>/dO2S6!#eu+PQ6gO3S6heQ6hQ4Sg01Z1S6i!u9$Sfe!uC/jO2S6j!uF/kO2S6lQ2!$_4'!#Lw%eO2S6!#7t$IQ6jO1S6n!tw/oO2S6pQ24!#VS%0Q1AQ6!%\q$Fg01ZKS6qQ6lQ6p!$GZ:ZmS6rQ!$G]+Dg01[MS6s!u,'6m!#T;Iefe!#T;%eO2O<Q6kQ6o!tE8Q!t@1Q6sQ6jQ6n!#Rx&n!x\,!ud'!wB'!ur,tOBOBQ23Q24!sC&24!tF%!#U99O!z[2P!#SC4u!sN&!#U9/uO1S6v!wX&OO2O3S6w!#U@CuQ6v!uF'vO2!tO'4b!s,%!vpHOfO!vp&OO2O<O<fLO4Q6w!#Up5P!uS2Q!$`f&6x!#_S&6yO2S6!$K%+1IQ6zO1S6{!%:]LqO2S6|!si0|O!$ZZ+!#Um$n!#me1nO!#Uj0nO2S6}fn!#Uj,n!#Uj/}!$Kg2!{N$~!sh$!t0$Z!t02Z!t02ZO2S70fZ!t0-Z!t0/70!t03[O2S71Q!#Vq']O!$I52]!#Vn6_O!$\n6!#IF9!#U|1!$?n'j!#VK?!sM-!#V=OHQ1Af4O2S72f2!#U4,!#U\/!#U?,!#U=~!#U='7!#U=C!#S6$c!#U=Z8!t/I!#U:+73!#~fda!u&$q!#U+f!$#Z/c!$xl%!$y|&!t0K!%4JKW!v0'!s/%`!t9$O3S74!#~X/!#Rte!#Rb&!|$8!#R?$!#7]$Af0f3!#R?&6!s9'!#R?$75!#R?,3f5O!$xa,5!$t9$!#QR'6O2!%4V&Df4!sH$!#Rj,!sF$!#Qg]!#QU%f0Q1Fft!#Q5-tO!%^A/ftQ2!$ob,yO2O1f4f5fefhflO!#P;$6i2h!#Q2$!#PW$!%M{$^!s+$_!s+$!#Q>%!s+$!#Q5M!s+$!#Q-7O7!#P@5?!tw$SfbO1!#AI$NQ19Q6a!%`8+bO!%`83O4g01\0!%`u/6!%q`/!sc'c!sc5!s\$!tV<d!tV%S76f0O4i2i1l!y]$if0!#E[%hQ1[O3S77fVO6!sp>c!uH&77O4!#Dh/O!#Dh&78!yp+NQ78O3S79eQ79!#Dh-!#D%%eO2!#@2%!#?t'7:!sd+PQ7:O3S7;eQ7;Q!$gl%!#Dd&fO2S7<!ti0fO1O1S7=O2S7>!#?_'!sK+!#:=$!s^$?O2S7@O3!#sF,!#?W%!#>{-!s9+Q1AQ5~!td&1f0O3!#sN17!t5$7<!uY&7<O2Q7>Q7@!#s__61!uR$?!vW'?O2Q7=Q7?!#s&N!#rj$fO1!s^'!#AcDff!#Ho%ff!#Ac$OB!#D;-6z!#A]%!w%+6{!v{&PO2O3S7B!#CZCzQ6{!#CZ&{O2!#BV&4b!s,%!tuHPf!$nG%!tE$<O<fMO4Q7B!#B`<!#Cr3U!#Cr1V!#FG37C!#C%-7C!#@I$!#CQ0!{[$D!sN0D!#CQ3o!#BG1o!#Ay'6~fo!#B=,o!#CG/~!#B=2pO!$fj+f[!s{2[!s_+71f[!s{-[!#C:/1!s{3\O2S7EQ!#C:'^!#C:3^!#C:6`!#C::Q!zY,!#Bb1!$b$'k!#q~$7F!#C44C!s727F!#C/3!#C134If1!#C0%3O2!#Bb~!#Bb,5!#pyH!$U$'!$NmY3`!$Nm0!#p[H!$|#J4K!$F=,^!$G<-!#@7U!%:40!#?t$!#jL&2!$<j/!zB$2Q!#k0&FQ1Gf2O2S7!$vv'Df2!#?p$Df2f4O2!$8c3!#?A6Kf0!{r&uO2f4fuQ1?f5fmO!#h?$!s+%!#>Tx!#hV&!#:['6!$4/%A!#:D/e!#>Q&A!#[U1!#<x&k!%wP$4i2j1z!vt$jf1fQf0!#=-2fQ!sX&j!sX&Q!#[I&iQ1jQ6x!#6U%p,3IMG!#=C/Q!#=C'HO!#<],HO3S7IeQ7I!#[,/S!#BU+lO2S7JO!#[,07K!sk+RQ7KO3S7LeQ7L!#[,/hO2S7M!sO+TQ7MO3S7NeS7OQ7NQ4SQ!#['&Q21fT!$v8$7PO1S7QQ1SfS!t:%RQ1kO!#Z{/Q7PO2S7S!#4{%SO2S7TO2S7UQ1l!#Zn6Q6qQ7RQ7U!#YJJ7QQ7S!$z`I7PQ7!%%X&7PO2O<!u3&Q7T!#:xISfS!#:x%SO2O<S7VOB!$|H%4e!#Z6=S!#:m'7Q!#WR&7WO2S7X!v_'!#Z,,7XO1S7YQ7TO3S7Z!#=JB7XQ7Y!uN'YO2!t?'4bfSO1S7[Q7VO<fPO4Q7Z!#<Z5T!#<Z1U!$9x17\O2S7]!#<5/!#V$%!#YHHuO2S7^O1S7_!si-^!yL%`!#<{/\!#;~1\!#;b+Ef\!#4T,\!#;~/E!#;~2]O!$~,0_!zs&a!$Je1!s7$!sk%!zp&aO2S7bQ7a!t;,Q7a!t<0bQ!$~,4`!$DS%Q!#=A'a!#=A3a!#=A6c!~O+c!${d9!$N'Z!#=w0!$r{+9!s/'!#Ym'!$zP&4xO3S7d!sX'!$zp&4{!$2@24|O3S7e!sF'!$zD'<Q!%lh$!s$1!#[;7!t^>!tP>!tB9D!tB\3<!$x8@!sX8!$vL&!#A35!$4W?!$sL,5Ef?!$4R=5F!sE/f?Q!%oC7!sR&G!sR05Q!$rQ55I!sv3l!$4g~!$4g1A!#]GH!$j[E!t/:BO6Q!#]{H!uFQ5OQ5TO7Q!$gQF!$1[E!#]s'S7!$]+C!$gFD!$faD!$e|a!$el2c!$el~q!#a;%!t0J!$e%[!$dfB!$dX2!#HC,!$7eZ!$78<F!$78/!ua;!$dJC!$cjD!#d\J4K!#dC7!s$7!$chv!s+$R!s+$S!s+$T!s+$U!s+$V!s+$!$8w/!s+$di2k4__p!tH%ki2l4__p!$c`$l!#<3b!#M?$?!#GA%0Q21f=f5O2!#f<&@Q!#f/%!sO%B!#Mh'!%?A&fC!#M`&!%sX'<O2S7gQ7g!s6&!$J-'fBQ1Df=!%`X&!s9$!$9N&Cf;O!$a@6CfF!$:H$!&9a$DfF!$`L$Df>f;!$:H+!t8%EO2!&0,$!$aQ6C!s_$!$aQ%E!$aQ&A!sU'fAfBO2fCO2Q5k!s9&>f?O2f@O!%aLJ!s+S!$aE~!$<+5!s+$k!s+$l!$<8$b!$<8-d!s0$fb!#j%-b!sD%21fc!#E8%h!sE-Q7hO2Q7cfcfdfb!$ai6!#N|&}O2O1S7ifxQ1lf4!$al'8f9f:f?f@fAf`fafffgfp!$aj&!s+$!#jg~!#jg>!u3$6!&U;$6yO4!$``&OQ7J!#K$&!%Ne$7j!s?$!#V:&T!$`W,!sn'!#K?$S!#}g&7k!#J:$l!%Qs'!#S%,Q7K!#GY'm!|I+QQ7mO3S7neQ7nQ!#Qo'!tD+U!t5$!$,u&nO2S7o!$,u,7pO1S7qO2S7r!te2!|,&!sg$7oO1S7s!}@/!xe&tO1S7uO1S7vO2S7w!#O6+!sa$DQ7s!#TF-xO2S7y!t8&!#K@%tO2S7zO2S7{!#iwI7AQ7rQ7y!#iCafUfU!#R5%UO2Q7qQ7x!#i@Q7p!sZ$!#TcIoQ7s!#Qg&!vk$!$//16tOBO<OBQ7wQ7{!#kqciQ1i!yX'iO2Q7vQ7z!uWSu!sZ'!#VgEtQ7!$dx&7t!#kp6!#Uu<u!#iX,|!#Ur6|O1S7}!#Ur%~!#UrC|Q7}!tY'}O!#Ur'!#Uk/~!#UkD!{k&V!#4`+oO!&O&3!#kh180!#V1-80!#V1E7_Q!#Ug0!tI,^!tI,w!tI8S81!#U31!s7$1!#U3,81O2S82Q8!#cv,Q81!#U3-82!#U34!tP&_!tP,x!us9!#lo,^!#Wo1^!tY1f^O2S83f^!#Wy,^!tV03!#Wy2_O!#V[+!t`&b!t`,{O!&Fg484!#W#-84!#V{3!sm&dQ7i!sa/S85O!#mVD!s%8!#SD1y!s/'!%Q`'!#Vi'}O!%R0';!#T;,!s/$6GQ!%Q=0!%IJ$8!%I/&8!%PU4!#W@'{O3!%JA-!#nX=!s+6lf:!#S,,!&1@6!$bK&:Q3K!%H:<m!sn05Q3I!#TA,!si-J!#T4w!$]FBcQ!%?o'!$[%%S87!#op`87Q!%?_L!tO%!%?_O!#pB,!#S7~!#S7`3!#S71q!#R,L!%4nga!%4n4!s}C!#W/,!t0@74!uQ$y!#P#;!#Ou{!&/uE!#N:$:!#D8%3!#7X+0f!#5i/f2O2S88!#8J-8!#6r,f!#6q,7GQ3zQ3z!#MO%=!sJ+5Q1Df;!&0;1!#M^/=f>!#M^+?!#M^&;!#7-%Df9f<O2!sx$7g!#DR+9Q1Df:!$6}-Q3{!%0<]!&0Oe!%-~%Q8!%%d%2!#L/1fxf4Q1iQ7ifd!#Ks/!#Kk$D!xo$!#Kk~!#Kk$M!vc,SQ1IQ7jO!#Jz5R!#@,%!#:~$9O3e!#A$&VQ19fl!#wO$2S8:g01\L!s:-6!t-28:!t-$89!#y;'7!$~X$!#y&17WO!$i8$j!%yi$T!#=C'!tB&m!tB&!ta%;!#y=4Q8;!#Bo+R!#DR+k!#BB&4g01\k!tH2U!$]D&!t3$n!$8L$8<Q7WO3O4S8=Q!$_82fV!sS&o!sS&>!$^r2!#D&0Q8>!#?T%7\!%%6$1000!s}5UQ8<O4S8?!ss5U!ss-<!ss'WO4S8@O2!tl9Q8>Q7\O3S8AO4!tA%g01]F!t@3Q7WO5Q2mQ8?Q8@f3f0O4O4Q8=!wt$:Q8A!$<@3fWf0!ws&!$;~+o!vf'[!tE$O3S8Bg01^b!vH'!ut%!#~92VQ8BO4f0i2m2BB!z`$m!s+%i2n2BK!s2$ni2o1!&#8$o!s7'p2B!#U-$p!s>-!s2%pi2q3_H!tp%qi2r2B!#]v$r!%,[$n201100001012!s/$0!#K[$oi2s3_H!#SL$s!sSEt3_H!%,B$t!sSEu3_H!$;t$u!sS'1!sS<v3_H!s3%v!sSEw2_H!s2$w!tT=i2x1!#3E$xQ!%4K$!%4/$!%3a/!%74$y!#V-&8CQ5z!#7/$8CQ5|O!%3->60Q8CQ8C!#MT%8C!%1?'64O<Q!%,V$6;Q!%+eC6>Q!%+C'6@Q6BQ!%'?$6DQ6F!#IF/D!#IF+]!#IF6D!#IF/D!#IF:F!sm,_!sm7E!v+&FO2S8G!#9/-g01_@S8H!sr,EQ6O!sf1!sc$g01_a!#5o&rQ1GO3S8IO1S8J!#L/&E!#;_'g01`:S8KQ!tH&O2Q8F!$2U+Q2!sT%rQ2Bg01`Wg01a=O2Q2leS8LO3Q1BQ8GQ2kQ8F!sg&g01acS8Mg01b?S8N!u#,G!us,`!us5!up&OeQ8OQ!u^$!%yU'Q!u1+1qfHO1!#=n+8K!s9+!&C%%p!s7/S8P!uC1!sB+Q!u4'!wx&P!#aO$8P!u}+MQ!u2$!$g<$!sr$QeQ8Q!#hyEWQ2Yg01c^S8R!#M|2!#{c+!&X/-k!#Md&S8S!#MP,!%ye'A!#NP'!so+5!%0~=!$>/-@!t#'T!#Np/O!#|>&8RQ8SQ!tw550Q!sY%!t^$B!s[&O!%1pJ!#Mf09Q3l!#{@-I!%n=0!#|Q17!%n\/!sQ21!t/;!s<%K!sU29!td1L!t$2!s=&J!%ouS!%+?^!%Vq'6I!#thE!s=8g01dJ!tOVe!#OE06S8U!#K+Gg01dnS8V!y0$PO2!#Md,!%[a'!%jW'S!~/$3Q5!$@e-!#wHY!#S8C^!&\PQ!s=:!u~JQ!uy&_!uy85KO3Q3^!ulN!#V=9!%jF<!#{h@S!#UA05V!$&WG!%dQC!#}i,!#SlC!%vK,!#Q=~!s+$!$_}?!s%0BQ3ef9O2Q8Ig01eQ!#8`$S8W!#9N+7!#9N,f:!&Y%$!#91'1Bf<Q2kf2!#8m'!s`,!#:|%8!%2}0!st/;O!$Gs/!#b\/7!#Qv+f7!#bQ,7!#R]-5!#R]+!s7%:!tC&9f!':s1!sF&9f<O3!sm$f8!#xRQ!#QUZ!$b3-!#A,2L!#>8+e!#@w$X!#A02Y!#<S%Z!#wH%pQ1qf!#sU'8[!#>G%K!s=/Q8KQ!s_&Q8[fKfLfJQ8Xf9Q8Z!#wN%6f:fEfFO!#Ie$6!#EQ+!tg%K!tg,d!#?y9f8O2ei2y2H!zo%yi2z2H!{%%zi2{2H!'28${i2|2H!'25$|i2}2H!%5O$}!#JR,!%6U$!#Sy$!#xZt4O4!#Nw%5nO2f0O6i2~2L!#L%$~!#:w&i303OFFpB2130i312HK!s2$1i321k!s1$2i331!tz$3!u^%2i342TE!s8$4i352HG!s2$5i362S!vz$36i372L!sJ%7i382L!v&$38i392BL!s2$9i3:2HfpB013:i3;2Ht!s2$;!#LAC3<2Ho!sR$<!sRE=2Hp!sR$=!sRC!s+$0!sL712P!sL$2133i3>2Hn!sx$>i3?1s!s1$?i3@1i!s1$@o").
Qed.

End Pieces.
End WithSegs.

(* The sixteen AT_RANDOM bytes as the canary word and the secret word. *)
Lemma testbit_bv_wrap : forall n z i, (0 <= i)%Z ->
  Z.testbit (bv_wrap n z) i = if (i <? Z.of_N n)%Z then Z.testbit z i else false.
Proof.
  intros n z i Hi. unfold bv_wrap, bv_modulus.
  destruct (Z.ltb_spec i (Z.of_N n)).
  - apply Z.mod_pow2_bits_low. lia.
  - apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma extract8_via64 : forall (r : bv 128) (h k : N), (k + 8 <= 64)%N ->
  bv_extract (h + k) 8 r = Z_to_bv 8 (Z.shiftr (bv_unsigned (Z_to_bv 64 (bv_unsigned (bv_extract h 64 r)))) (Z.of_N k)).
Proof.
  intros r h k Hk. apply bv_eq. rewrite Z_to_bv_bv_unsigned. rewrite !bv_extract_unsigned, Z_to_bv_unsigned.
  apply Z.bits_inj'. intros i Hi.
  rewrite !testbit_bv_wrap, !Z.shiftr_spec, testbit_bv_wrap, Z.shiftr_spec by lia.
  change (Z.of_N 8) with 8%Z. destruct (Z.ltb_spec i 8); [|reflexivity].
  replace (i + Z.of_N k <? Z.of_N 64)%Z with true by (symmetry; apply Z.ltb_lt; lia). f_equal. lia.
Qed.

Definition draw_canary (d : EntryDraw) : Z := bv_unsigned (bv_extract 0 64 (ed_random d)).
Definition draw_secret (d : EntryDraw) : Z := bv_unsigned (bv_extract 64 64 (ed_random d)).

Lemma draw_canary_range : forall d, (0 <= draw_canary d < 2^64)%Z.
Proof. intros d. unfold draw_canary. pose proof (bv_unsigned_in_range 64 (bv_extract 0 64 (ed_random d))) as H. unfold bv_modulus in H. cbn in H. lia. Qed.
Lemma draw_secret_range : forall d, (0 <= draw_secret d < 2^64)%Z.
Proof. intros d. unfold draw_secret. pose proof (bv_unsigned_in_range 64 (bv_extract 64 64 (ed_random d))) as H. unfold bv_modulus in H. cbn in H. lia. Qed.

Lemma at_random_bytes_split : forall r : bv 128,
  at_random_bytes r = le8 (Z_to_bv 64 (bv_unsigned (bv_extract 0 64 r))) ++ le8 (Z_to_bv 64 (bv_unsigned (bv_extract 64 64 r))).
Proof.
  ltac2:(KReplay.run1z (kr_t_InitMem ()) [] "#$Yvp%1p%2p%3p%4p'2g000oS10g001RS11g0020S12Q!s%4g002US13O1O1S14O1S15O1S16O1S17O1S18!sA%9O1g017OS1:g008ZS1;g01enS1<g00FDS1=Q11Q18O1S1>g00CZS1?Q1>Q1=Q1>g01fNS1@Q19g01g7S1AQ1>f0O4O2O2S1BO2S1Cg00;6S1Dg00=MS1EQ!t[%FQ1FO2S1GO2S1HQ1;g003:S1Ig000OS1JQ10!tK$!sT$KO1S1LO1S1Mg00C:S1NQ1LQ!tJ$Q1AQ1Kf1O4Q!s<0K!s<81Q!u~%O!sD;!vc,ZAS1PQ!vf'Q!s,%RO1S1S!sc;!v|$T!t%BQ1P!s+$!t#&UO1!s/%VO1S1W!sc>!tJ$XO1S1Y!t1G!u2,Z!t1'[O1S1\!sc8>!syG4!so%!ss%]!sX>V!sI%^!s{GU!s{/_!sX>X!sI%`!s{GQ!s{/a!sX>[!sI%b!s{GZ!s{/c!sX&g00D@S1dQ!z_%eO3S1fO3S1gO3S1hO3S1iO3S1jO3S1kO3S1lO3S1mO3S1nO3S1oO3S1pO3S1qO3S1rO3S1sO3S1tO3S1u!t`'?!{9$=!wp$!};,!{j->f1!}1%O2S1vO2S1w!sb1<Q1v!},$O2S1x!sB/f0O2S1y!sU2f0!}[&zO2S1{!ss4z!sE&|O2S1}!sE4|!sE&~O2S20!sE4~!sE%21O2S22!sE321!tx'23!uxI>!ux124O2S25!s~44!tE&6O2S27!sE46!sE&8O!ta58!sB&9!sB69!sB&:!sB6:!sB&;!sB6;!sB&<!sB6<!uy&Q1eO3!s$1S2=!s93O3i201zpB0120Q1:Q1;!w-$CQ1DQ1G!t6&>O2S2?!sB$IQ1MQ!yv,!yC+x!wq4vQ1G!vs%@!sB'!yB+!y,+!xo'!xY+22Q!tt7!to92>!to&AO2S2B!toH!t\,!tx-2>!tx%C!txH!toNA!to&DO2S2E!toQ!t\,!tx/A!tx%F!tx?!toND!to&GO2S2H!toZ!t\,!tx/D!tx%I!tx6!toN!zB'JO2S2K!toc!t\,!tx/!zf&L!tx,!toH!#3[?!#@`&2MO2S2N!{s$S2O!u7l!t|,!u@/J!tB%P!sK'!#4y&!#4c+!}:I!s/&3!#3L5!v7E2N!|_$S2Q!udu!uQ?!#7U-!xA&R!sB'!umJ!udZAO2S2S!ud~!ud5!uQ,!um-!#4v&T!sB'!umA!udZDO2S2U!ud~!ud>!uQ,!um/!#5k%V!sB'!um8!udZ!}n$W!ud~!udG!uQ,!um/!#6`%X!sB'!um/!udZJO2S2Y!ud~!udP!uQ,!um/!~:&Z!sB'y!udS!#63-Cg01gUS2[Q1AO1!t$%\!sI$!uv%NQ1Lf0Q1tO!#E%'!v$~!v$E!um,!v1/J!#Cy9!s$3S2]O3i211b!v,$1!v,5Q2[Q1KO1S2^!v'%_Q!v'1!#9g0!vU/`!sG%f0Q1sO3O3Q2]!w=&!t6;OO1S2a!sd%b!t63!sv'!t?1!td&c!t:,r!uQ%!t<ESO1S2d!sf%e!t<<!t%'!tE1!ts&f!tE,q!vr'!tGETO1S2g!sh%h!tGE!t4'!tP1!u/&i!tP,p!xF,!tREWO1S2j!sj%k!tRN!t?'!t[1!uC&l!t[,o!y}/!t]EYO1S2m!sl%n!t]W!tJ'!tf1!uW&o!tf,n!tf/!thG\O1S2p!sn%q!th`!tU'!tq1!uk&r!tq,m!tq1!ts@2N!}&1s!tpi!t]'!ty1!u|&t!ty,l!ty3!t{D!}f&u!tvr!tc'!t;-4!v81v!u+,k!u+5!u-D!~O&w!u-{!tn'!u71!vL&x!u2,j!u27!u4D!#33%y!u4~!u4%2x!u=7!v[&z!u=,i!u=9!u?D!#3o%{!u?~!u?2!u+'!uH1!vo&|!uH,h!uH;!uJD!#4S%}!uJ~!uJ;!u7'!uS1!w'&~!uS,g!uS=!uUD!#57$30!uU~!uUD!uB'!u^1!w?%31!u^,f!u^?!u`D!#5v$32!u`~!u`M!uM'!ui1!wS$!uf,!#DOC!uh3;Q1C!#J+,!t/%!#K-'!~[41vQ1E!#p<$33!v<%4!sJ:RO1S35!sJ%6!sJ:7O1S37!sJ%8!sJ:VO1S39!sJ%:!sJ:XO1S3;!sJ%<!sJ:[O1S3=!sJ%>!vi5g00;oS3?!vn,!#Vx8!um%!s?75!s?;7!s?;9!s?;;!s?;!u6$!xU4S3@!xX?!#Oi&2N!xX4!#LY3!x=+!wz+!w_+!wD+!w%+!vf,yQ!tQBg00^<S3A!tJ-!uN%C!u_51C!#aJ$3B!sB3H!s722?!s73!sY32E!s73!sj4K!s73N!wB6N!ta&!t}32O!s73Q!s73S!s73U!s73W!s73YO!#OSG3DO2!tl&3?O2g01h3S3EQ2NO1O6!vi&3?O2Q3EQ1C!s;%!#4v-\!s/'_!s/'b!s/'e!s/'h!s/'k!s/'n!s/'q!s/'s!s/'!#VL&2!yo'2!#3R&2!#ZI&2!#]8&3!#`#&3!ucGQ3DO3e!#eY$g01hWS3FQ1>Q1\O2!#t[$4g01i4S3Gf0!s?%g01:=S3Hg01jTS3IQ3FQ1\Q1KO2S3JQ1>O2g00;SS3KQ1DQ3=!xR&LQ1E!$$o$3MO2S3Ng01;bS3Og01k0S3PQ1;Q3IQ2[Q3Kg01kNS3QQ3JQ3Lg01=GS3RQ3P!s%&1;!s%&3FQ2[!s%&1Dg01knS3SQ1\Q3=Q3A!sI$=!uB$Q1F!s7&!t^%TOBQ1>Q3M!sM'!td$UO<Q1dg00_;S3VO1Q1JQ3VO1g00_gS3WQ1;!s3$`ES3X!s3+cS3Yg00aGS3Z!s;'b2S3[g00bQS3\Q3\g00c1S3]g00cQS3^Q1;g0125S3_!$&r$d<S3`!u#+!s1%!ty%aO3g010IS3b!s>&!t{%cO4g00eFS3dO7g00efQ!tN&Q3]O2S3eg00fHf0f2Q3Ag00g:S3fg00gZS3gO2Q1IQ!s6$h:f0f2O2Q3gO3dg00hf!t4$?f1O3O4S3hi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q3Nf0i257__arith!s<$5O4S3iO4O6!#lb%!z&&Y!z&+Q!y}+YQ3HQ!ys&Y!ys&j!ys$Q!yn&!v;'k!v'&lQ3OQ!y\1Q3QQ3jQ3kQ!yRFQ3S!tE$;!x~';!yM,!yB-!y7%Q!y2/Q!y,&Q!y$&Q3Y!wN,[Q!xl$Q3]Q!xb$Q!x]$!x5';O2Q3aO3Q3bQ3cO4Q3dO7Q3eQ3!vQ%2!v|%!vs'lf0!vh,m!vh5W!vh6W!vh-W!vh&n!vh0!#|?%3o!vh&p!vh:nQ3o!vhLWQ39!vh'9!vh~!vh'9!vhQp!vh/q!vh5T!vh6T!vh-T!vh&r!vh07!vh&s!vh&t!vh:rQ3s!vhLTQ37!vh'7!vh~!vh'7!vhQt!vh/u!vh5S!vh6S!vh-S!vh&v!vh05!vh&w!vh&x!vh:vQ3w!vhLSQ35!vh'5!vh~!vh'5!vhQx!vh/y!vh5O!vh6O!vh-O!vh&z!vh03!vh&{!vh&|!vh:zQ3{!vhLOQ33!vh'3!vh~!vh'3!vhQ|!vh/}!vh5K!vh6K!vh-K!vh&~!vh,G!v]%40!v]:~!sI$!v]J!vL&!vU~a!vMN40!vM-41!vM5A!vM6A!vM-A!vM%42!z70?!z7%43!vX&4!vX942Q43!vXLAQ3?!z7'?!z7~!z7'?O2S45!vkO4!vk/6!vk2A!#H$-!vk&AQ1\Q!#AN3A!#AN5AQ1YQ!#>63A!#>65AQ1WQ!#:v3A!#:v5AQ1TQ!#7^3A!#7^5AQ1SQ!#4F3A!#4F5AQ1OQ!}-04!sH5KQ!z%4A!z%6AQ1AQ!vf'!#Sk-!s\$!so$!sT$!s<0K!s<8O!s<8S!s<8T!s<8W!s<8Y!s<8\!s<8>!s<8]!s<8^!s<8_!s<8`!s<8a!s<8b!s<8c!s<+!#S%D47!#PG&<Q2W!~F$g01lOS48!$++$Q1F!};a45!|}$a!#89CK!#3o&!},'S49!yC%<Q2U!s@$Q!td&DQ1FQ!sD-S!sD0A!sD2Q!sD0>!sD2O!sD/1G!sD13C!sD0F!sb2H!sD+1C!vJ&!sD-E!sD0!u&3B!sD0!u&3?!sD0!u&21!tF0!u&4!t$0!u&1!},$47g00B]S4:Q1Lg01m6S4;g00?]S4<Q!s%7g00@<!$NF+!$NL%4=!#]5$4;Q4=Q2NO2O3!ya$IQ1Mg01Raf0O1Q!t5'HFS4>Q1BO1Q4>Q2MO1!sU$i261rpB0126o").
Qed.

Definition rnd_bytes (d : EntryDraw) : list byte := at_random_bytes (ed_random d).
Lemma rnd_bytes_length : forall d, length (rnd_bytes d) = 16%nat.
Proof. reflexivity. Qed.

Lemma rnd_bytes_split : forall d,
  rnd_bytes d = le8 (Z_to_bv 64 (draw_canary d)) ++ le8 (Z_to_bv 64 (draw_secret d)).
Proof. intros d. apply at_random_bytes_split. Qed.

Definition entry_atop (en : ExecEntry) : Z := (bv_unsigned (en_sp en) - stack_max_size)%Z.
Definition entry_secret (en : ExecEntry) : Z := draw_secret (en_draw en).
Definition entry_canary (en : ExecEntry) : Z := draw_canary (en_draw en).



(* ------------------------------------------------------------------------- *)
(* The launch conjunct, read as arithmetic.  [launch_sp_le_top] ...          *)
(* [stack_window_lo_valid] are the model's own lemmas (Common/StepTac.v and   *)
(* Common/StoreOk.v of linux-process-semantics), copied here because this        *)
(* library does not vendor those two files.                                  *)
(* ------------------------------------------------------------------------- *)

Lemma geom_of_launch : forall v inp (sp brk mbase : word) draw,
  entry_launch_ok_va v (mkEntry sp brk mbase draw) inp ->
  geom_ok (kb_rseq (in_kernel inp)) sp (ed_top draw) (in_argv inp) (in_envp inp) (in_execfn inp).
Proof.
  intros v inp sp brk mbase draw Hok.
  cbn [entry_launch_ok_va] in Hok.
  destruct Hok as (_ & (_ & _ & Hhi) & _).
  unfold launch_sp_hi, align_down16 in Hhi. unfold geom_ok, head_len, lsb.
  pose proof (Z.mod_pos_bound
    (bv_unsigned (ed_top draw) - 8
     - Z.of_nat (launch_string_bytes (in_argv inp) (in_envp inp) (in_execfn inp)))
    16 ltac:(lia)) as Hm.
  lia.
Qed.

Lemma top_of_launch : forall inp (sp brk mbase : word) draw,
  entry_launch_ok_va Sv48 (mkEntry sp brk mbase draw) inp ->
  (bv_unsigned (ed_top draw) <= sp_window_hi)%Z.
Proof.
  intros inp sp brk mbase draw Hok.
  cbn [entry_launch_ok_va] in Hok.
  destruct Hok as ((_ & Htop & _) & _ & _). exact Htop.
Qed.

Lemma block_head_size_le : forall rseq argv envp,
  (Z.of_nat (block_head_size rseq argv envp)
   <= 8 * Z.of_nat (length argv) + 8 * Z.of_nat (length envp) + 512)%Z.
Proof.
  intros rseq argv envp.
  unfold block_head_size, block_items, auxv_size, auxv_count.
  pose proof (Nat.mod_upper_bound
                (length argv + length envp + 3) 2 ltac:(lia)).
  destruct rseq; lia.
Qed.

Lemma launch_sp_le_top : forall inp (top sp : word),
  valid_launch_sp top inp sp ->
  (bv_unsigned sp <= bv_unsigned top)%Z.
Proof.
  intros inp top sp [_ [_ Hhi]].
  unfold launch_sp_hi, align_down16 in Hhi.
  pose proof (Nat2Z.is_nonneg
    (launch_string_bytes (in_argv inp) (in_envp inp) (in_execfn inp))).
  pose proof (Nat2Z.is_nonneg
    (block_head_size (kb_rseq (in_kernel inp)) (in_argv inp) (in_envp inp))).
  pose proof (Z.mod_pos_bound
    (bv_unsigned top - 8
     - Z.of_nat (launch_string_bytes (in_argv inp) (in_envp inp)
                                     (in_execfn inp))) 16 ltac:(lia)).
  lia.
Qed.

Lemma launch_top_minus_sp : forall inp (top sp : word),
  valid_launch inp ->
  valid_launch_sp top inp sp ->
  (bv_unsigned top - bv_unsigned sp <= 2101782)%Z.
Proof.
  intros inp top sp [_ Hb] [_ [Hlo _]].
  unfold launch_bytes, e2big_limit in Hb.
  unfold launch_sp_lo, align_down16 in Hlo.
  pose proof (block_head_size_le (kb_rseq (in_kernel inp))
                (in_argv inp) (in_envp inp)).
  pose proof (Z.mod_pos_bound
    (bv_unsigned top - 8
     - Z.of_nat (launch_string_bytes (in_argv inp) (in_envp inp)
                                     (in_execfn inp))
     - 4095) 16 ltac:(lia)).
  lia.
Qed.

Lemma page_round_up_Z_fixed : forall n,
  (n mod page_size = 0)%Z -> page_round_up_Z n = n.
Proof.
  intros n Hn. unfold page_round_up_Z, page_size in *.
  apply Z.mod_divide in Hn; [|lia]. destruct Hn as [k Hk]. subst n.
  replace (k * 4096 + 4096 - 1)%Z with (k * 4096 + 4095)%Z by lia.
  rewrite Z.div_add_l by lia.
  replace (4095 / 4096)%Z with 0%Z by reflexivity. lia.
Qed.

Lemma mmap_gap_sv48 : forall kb,
  mmap_gap Sv48 kb
  = (let g := (stack_max_size + (stack_guard_gap_bytes kb
                 + if kb_aslr kb then stack_rnd_max else 0))%Z in
     if (g <? mmap_min_gap)%Z then mmap_min_gap else g).
Proof.
  intros kb. pose proof (stack_guard_gap_bytes_bounds kb) as Hgg.
  unfold mmap_gap. cbv zeta.
  rewrite Z.mod_small
    by (unfold two_pow_64, stack_max_size, stack_rnd_max;
        destruct (kb_aslr kb); lia).
  assert (Hmax : mmap_max_gap Sv48 = 117281240296105%Z)
    by (vm_compute; reflexivity).
  rewrite !Hmax.
  unfold mmap_min_gap in *. rewrite !Z.gtb_ltb.
  destruct (kb_aslr kb); cbv beta iota delta [andb];
  [ destruct (stack_max_size
              <? stack_max_size + (stack_guard_gap_bytes kb + stack_rnd_max))%Z
      eqn:Ein
  | destruct (stack_max_size
              <? stack_max_size + (stack_guard_gap_bytes kb + 0))%Z
      eqn:Ein ];
  try apply Z.ltb_lt in Ein; try apply Z.ltb_ge in Ein;
  cbv beta iota delta [andb];
  repeat (match goal with
          | |- context [(?x <? ?y)%Z] =>
              let E := fresh "E" in destruct (x <? y)%Z eqn:E;
              [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]
          end;
          cbv beta iota delta [andb]);
  unfold stack_max_size, stack_rnd_max in *; lia.
Qed.

Lemma mmap_gap_sv48_mod : forall kb,
  (mmap_gap Sv48 kb mod page_size = 0)%Z.
Proof.
  intros kb.
  assert (H4096 : forall x : Z, ((4096 * x) mod 4096 = 0)%Z)
    by (intro x; rewrite Z.mul_comm; apply Z_mod_mult).
  rewrite mmap_gap_sv48. cbv zeta.
  unfold stack_guard_gap_bytes, mmap_min_gap, stack_max_size,
    stack_rnd_max, page_size.
  destruct (_ <? _)%Z;
    [ replace (128 * 1024 * 1024)%Z with (4096 * 32768)%Z by reflexivity;
      apply H4096 |].
  destruct (kb_aslr kb);
    [ replace (8 * 1024 * 1024
               + (4096 * stack_guard_gap_pages kb + 1073737728))%Z
        with (4096 * (264191 + stack_guard_gap_pages kb))%Z by lia
    | replace (8 * 1024 * 1024 + (4096 * stack_guard_gap_pages kb + 0))%Z
        with (4096 * (2048 + stack_guard_gap_pages kb))%Z by lia ];
    apply H4096.
Qed.

Lemma stack_window_lo_ge_sp : forall inp (sp brk0 mbase : word) draw,
  entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp ->
  (bv_unsigned sp - stack_max_size
   <= stack_window_lo (in_kernel inp) mbase draw)%Z.
Proof.
  intros inp sp brk0 mbase draw (_ & Hsp & _).
  pose proof (launch_sp_le_top inp (ed_top draw) sp Hsp).
  unfold stack_window_lo.
  apply Z.le_trans with (bv_unsigned (ed_top draw) - stack_max_size)%Z;
    [lia | apply Z.le_max_l].
Qed.

Lemma launch_base_gap_le : forall kb mbase,
  valid_launch_base Sv48 kb mbase ->
  (bv_unsigned mbase + stack_guard_gap_bytes kb
   <= va_stack_top Sv48
      - (if kb_aslr kb then 0x407ff000 else 8 * 1024 * 1024))%Z.
Proof.
  intros kb mbase (r & Hr & _ & _ & Heq).
  pose proof (stack_guard_gap_bytes_bounds kb) as Hgg.
  rewrite Heq. unfold mmap_base_of.
  assert (Hdiv : (page_size
                  | va_stack_top Sv48 - mmap_gap Sv48 kb - page_size * r)%Z).
  { apply Z.divide_sub_r; [apply Z.divide_sub_r|].
    - exists 34359738368%Z. vm_compute. reflexivity.
    - apply Z.mod_divide; [unfold page_size; lia|]. apply mmap_gap_sv48_mod.
    - exists r. unfold page_size. lia. }
  rewrite page_round_up_Z_fixed
    by (apply Z.mod_divide; [unfold page_size; lia | exact Hdiv]).
  rewrite mmap_gap_sv48. cbv zeta.
  unfold mmap_min_gap, va_stack_top, sp_window_hi, stack_max_size,
    stack_rnd_max, page_size in *.
  destruct (kb_aslr kb); cbv beta iota;
  repeat (match goal with
          | |- context [(?x <? ?y)%Z] =>
              let E := fresh "E" in destruct (x <? y)%Z eqn:E;
              [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]
          end;
          cbv beta iota);
  lia.
Qed.

(* Both floors of the zero window are at least 6144513 bytes below [sp]
   for every launch the fifth conjunct of [Run.valid_entry_va] admits. *)
Lemma stack_window_lo_valid : forall inp (sp brk0 mbase : word) draw,
  valid_launch inp ->
  entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp ->
  (stack_window_lo (in_kernel inp) mbase draw
   <= bv_unsigned sp + 2244095 - stack_max_size)%Z.
Proof.
  intros inp sp brk0 mbase draw Hlaunch (Htop & Hsp & Hbase).
  pose proof (launch_top_minus_sp inp (ed_top draw) sp Hlaunch Hsp) as Hd.
  pose proof (launch_base_gap_le (in_kernel inp) mbase Hbase) as Hg.
  destruct Htop as (_ & Hhi & Hlo).
  unfold stack_window_lo, stack_max_size,
    va_stack_top, sp_window_hi, stack_rnd_max, page_size in *.
  destruct (kb_aslr (in_kernel inp)); cbv beta iota in Hg, Hlo;
    apply Z.max_lub; lia.
Qed.
