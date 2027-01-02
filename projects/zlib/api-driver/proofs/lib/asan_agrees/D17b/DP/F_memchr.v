(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]







































 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrP.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_F_memchr () := KReplay.lz_vm "#$;1I47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!u_25Logic2eq00C56Stdlib6ZArith6BinInt1Z6to_nat!sF<3subC!uX@;bv_unsigned!tO83and!tP>2le!v>>Z01!s`>tC;9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b2DP8F_memchr!s^&3NOBC!u68no!v>=6modulo!v^=add!uU@2C9!u9T3Lib4Exec3evtC:!uy\5DPImg5psegs!sm^!vh+;!s,%_post!uMZ6MState2MS!sgZ5Frame3mkR!zuA7Z_to_bv!|gG1K!#3%:6option!x4\8PropExec7seg_romK!#4Z?1!{Vn7A_bound!{A=of!~y$!ur<length!{a=powC4!sC&9micromega;ZifyClasses7rew_iff!sj=max!sjB5mkrel!}p87iff_sym!t,34Znat5Nat2Z7inj!tP$!t3Dapp!sK68ZifyInst@!vL%_!#6N$_eqK!#73:1!t]>9is_nonneg!v1<8max_spec!#8<8or00!tv69SatDivModCZ_mod!t4&!t;C>pow_po!tc'!tA84True!#8/=:pow!sf9!yb,:comparison!sp>7!sL%e!|3<4list02I!uv5:ZM!xF,!s|$!{l$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol!#4Q-!#9[53!#3]@2!u{N1!wCB1I!sFA!w776VarMap1t03!sD@1!sD@!xe7!sD,!tF75Tauto8GFormula08I!wUC7!sQ'!|r7!su%5eK!#Db/!u|3uni!t\?4kind!u`8!t|36!sJF5!sJF4K!ulL1!zE>5PExpr!sI8!st13Op2!tg8!sp24!sIE2K!w,A!t[J!sMJ3!vkF3!y-<8B!sJ&!sH6!|{-CZ!sT$Checker_sou!yc?bool!#J~-!sF81!t@A=!t@0!sR6!|S&4find!#?gm8readable!#K}9x00!uo<!#BV&!}=,5Lists4List9nth_error!#C>C1!#C>Y3Arr<!t5+_l!#A\25Peano2lt!t-^9u8ro_read!sk[Mem2wa!#?U=6inj_lt!sH>8inj_succC4ELinuxProcessSemantics?!s<2>Riscv!sE+=ov!u9$_bytes!#C+78eq_ind_r!#Gjb6v_addi!#In@9bv_!#Qc$K!#TgC1!sqAD!#Ja%_obligation_1!vF;5!v6$7Prelude4zext!t+A:bv_extract!#V>?1!w`K6BvBase@le!wS%_to_wor!yt_3zxb!se^Azext!u['!tc$!#D%<add_0!y:\4StepD!#WM&_!x#'add!wKA6!sK'!xCHsext!{'c9b_add!sp_StepFast<sf_load_goal!ssc;sf_evt_stepK!v+@5Instr5instr06!sRHmsiz!#Sl>!#:e$2K!wLItree!sSQ1!#53Y:fetch!|S%!shY8is_ecall!#=y<prod00I!w:M!#>M=!sr$!#4QBDecodeC:d!s-$_any!ySc?sf_install!zP$K!vKY>machine_result01!v3A3Sem4core00K!sOJ!#7dI9bvmap_setI!#;\Y!u@'state00!w#c7sf_reflC!u^D5alu64!}LHaluop!#AX[!#5#'8alu_addi!#3=M8!v/c8sf_congT!#]T;3fs!#]q<3snd!t}N5!sRG;branch_cond!z#K6bv_eqb!v+k1!#9If!u=&pc!#CS76!#CS$!#`_<!uE]7ZBridgeBinr64!#n2'_lit!sxb5zr!#g0/!x|2!#]3-2!sLH!#q@85False!#7F3!#_+-1!vs89!s_$!vv1N!vv+Nat1N2le!u{b:zr_mod_any!#T#D7!#g\<eqb_eq!#P6m!#ml&tail!#e}A;!#gv%_rev!#Dy<eqb_n!tqp5NOB_S!#LL;trans!#LLfndi!uM<4lan!#IBZ!#q+%A!|b/_wrap!#pRAbv!sL$!#9EM:!#9Ehndi!vnfsltu!#;yD2w!#h`<3b2z!sC=lt!#5Bb6zr_lit!}GE3!~\c!v+%_b2z!yZa6w0!u$%!y%L5!y%hsltu!#=IM:!vNb;zr_lan!#9t$!#3Ol:!#5B%mid!$#r8iff!s?,7!#5M%9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&>iff_Tran!#{@$!t9??eq_proper_proxy!u|nAb2z_word_zero!#xo?6ltb_ge!#epE9!#w78or02!#@X;sym!y>b<zb!y>%mask!#:1<div_mo!#Am=mul!sC=di!#;4<=mod_pos!#~'A!sM$neg!sM25!vi$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#hK?!#sb/!#k#F7!#5bD5!#~K8f_equa!ve=9add_assoc!#IES2!#Jh;4negb!t^85proj!#ka+4Bool!s'$=negb_true!{`$!z>Y9LiaTuning9zify_done!t:6>!t:$f!#E5$ff".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

(* unused in this slice, removed at assembly: memchr_entry *)
(* ================================================================= *)
(** ** Local lemmas: xor with a broadcast byte is bytewise (candidate for Lib/Bytes) *)
(* ================================================================= *)
Section ZFacts.
  Open Scope Z_scope.
  Lemma lxor_lt_256 : forall a b, 0 <= a < 256 -> 0 <= b < 256 -> 0 <= Z.lxor a b < 256.
  Proof.
    intros a b Ha Hb. pose proof (Z.lxor_nonneg a b) as Hnn. split; [lia|].
    destruct (Z.eq_dec (Z.lxor a b) 0) as [->|Hnz]; [lia|].
    apply (proj2 (Z.log2_lt_pow2 (Z.lxor a b) 8 ltac:(lia))).
    pose proof (Z.log2_lxor a b ltac:(lia) ltac:(lia)) as Hl.
    assert (Z.log2 a < 8). { destruct (Z.eq_dec a 0) as [->|]; [cbn; lia|]. apply Z.log2_lt_pow2; lia. }
    assert (Z.log2 b < 8). { destruct (Z.eq_dec b 0) as [->|]; [cbn; lia|]. apply Z.log2_lt_pow2; lia. }
    lia.
  Qed.

  Lemma lxor_split : forall x y x' y', 0 <= x < 256 -> 0 <= x' < 256 -> 0 <= y -> 0 <= y' ->
    Z.lxor (x + 256 * y) (x' + 256 * y') = Z.lxor x x' + 256 * Z.lxor y y'.
  Proof.
    intros x y x' y' Hx Hx' Hy Hy'.
    pose proof (lxor_lt_256 x x' Hx Hx') as Hl.
    apply Z.bits_inj'. intros i Hi. rewrite Z.lxor_spec, !testbit_split by lia.
    destruct (i <? 8); rewrite Z.lxor_spec; reflexivity.
  Qed.

  Lemma le_val_nonneg : forall bs, bytes_ok bs -> 0 <= le_val bs.
  Proof. intros bs H. pose proof (le_val_range bs H). lia. Qed.

  Lemma le_val_xor_bcast : forall bs c, bytes_ok bs -> 0 <= c < 256 ->
    Z.lxor (le_val bs) (c * ones (length bs)) = le_val (map (fun b => Z.lxor b c) bs).
  Proof.
    induction bs as [|b bs IH]; intros c Hok Hc.
    - cbn. rewrite Z.mul_0_r. reflexivity.
    - inversion Hok as [|b0 bs0 Hb Hbs]; subst. cbn [le_val ones length map].
      replace (c * (1 + 256 * ones (length bs))) with (c + 256 * (c * ones (length bs))) by lia.
      rewrite lxor_split; try lia.
      + rewrite IH by assumption. reflexivity.
      + apply le_val_nonneg. exact Hbs.
      + pose proof (le_val_range (repeat 1 (length bs))) as Hr. assert (0 <= ones (length bs)); [|nia].
        clear. induction (length bs); cbn; lia.
  Qed.

  Lemma bytes_ok_xor : forall bs c, bytes_ok bs -> 0 <= c < 256 -> bytes_ok (map (fun b => Z.lxor b c) bs).
  Proof.
    intros bs c H Hc. unfold bytes_ok in *. rewrite Forall_map. eapply Forall_impl; [|exact H].
    intros b Hb. apply lxor_lt_256; assumption.
  Qed.

  Lemma In0_xor : forall bs c, In 0 (map (fun b => Z.lxor b c) bs) <-> In c bs.
  Proof.
    intros bs c. rewrite in_map_iff. split.
    - intros (b & Hb & Hin). apply Z.lxor_eq in Hb. subst. exact Hin.
    - intros Hin. exists c. split; [apply Z.lxor_nilpotent| exact Hin].
  Qed.
End ZFacts.

(* ================================================================= *)
(** ** Specification *)
(* ================================================================= *)

(** [buf] are the known bytes at [a0]; the caller must know enough of them
    ([StrFun.memchr_ok]): all [n] when there is no match, otherwise up to the
    end of the aligned 8-byte word holding the first match (or all [n]) —
    FRAMEWORK §12; [StrFun.memchr_ok_cstr] is the NUL-terminated-string instance. *)
Definition memchr_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (buf : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1
                 (Z_to_bv 64 (memchr_res (bv_unsigned a0) (bv_unsigned a1 mod 256) (bv_unsigned a2) buf))
                 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ bytes_at psegs m' (bv_unsigned a0) buf.

Section Proofs.
  Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (buf : list byte).
  Hypothesis MI : mem_inv psegs m.
  Hypothesis BUF : bytes_at psegs m (bv_unsigned a0) buf.
  Hypothesis OK : memchr_ok (bv_unsigned a0) (bv_unsigned a1 mod 256) (bv_unsigned a2) buf.
  Let MU : munch [] m m := munch_refl [] m.
  Let WM : wmono psegs m m := wmono_refl psegs m.

  Notation A := (bv_unsigned a0).
  Notation n := (bv_unsigned a2).
  Notation c := ((bv_unsigned a1) mod 256)%Z.
  Notation len := (Z.of_nat (length buf)).
  Notation POST := (memchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 buf m).
  (* t0 (x5), a0 (x10), a2..a7 vary; a1 holds c *)
  Notation ST pc x5 x10 x12 x13 x14 x15 x16 x17 :=
    (MS (mkR ra sp gp tp x5 t1 t2 s0 s1 x10 (Z_to_bv 64 c) x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m (seg_rom psegs)).
  Notation CMAGIC := 72340172838076672%Z.      (* 0x0101010101010100 *)
  Notation HIGHS := 9259542123273814144%Z.     (* 0x8080808080808080 *)
  Notation ONES := 72340172838076673%Z.       (* 0x0101010101010101 *)

  (** no byte equal to [c] before index [i] *)
  Definition NOB (i : Z) : Prop :=
    forall j b, (j < Z.to_nat i)%nat -> nth_error buf j = Some b -> bv_unsigned b <> c.

  Lemma A_bound : (0 <= A /\ A + len <= 2^64 /\ 0 <= n < 2^64 /\ 0 <= c < 256)%Z.
  Proof.
    pose proof (bytes_at_bound _ _ _ _ BUF).
    pose proof (bv_unsigned_in_range 64 a2) as R. unfold bv_modulus in R. cbn in R.
    pose proof (Z.mod_pos_bound (bv_unsigned a1) 256). cbn. lia.
  Qed.

  Lemma NOB_0 : NOB 0.
  Proof. intros j b Hj. cbn in Hj. lia. Qed.

  Lemma NOB_S : forall i b, (0 <= i)%Z -> NOB i -> nth_error buf (Z.to_nat i) = Some b -> bv_unsigned b <> c -> NOB (i + 1).
  Proof.
    intros i b Hi H Hn Hb j b' Hj Hn'.
    destruct (Nat.eq_dec j (Z.to_nat i)) as [->|NE]. { rewrite Hn in Hn'. injection Hn' as <-. exact Hb. }
    eapply H; [|exact Hn']. lia.
  Qed.

  (** what [memchr_ok] gives *)
  Lemma ok_cases :
    (exists j b, Z.of_nat j < n /\ nth_error buf j = Some b /\ bv_unsigned b = c /\
       (forall j' b', (j' < j)%nat -> nth_error buf j' = Some b' -> bv_unsigned b' <> c) /\
       (n <= len \/ Z.of_nat j + 1 + (- (A + Z.of_nat j + 1)) mod 8 <= len))%Z
    \/ ((forall j b, (Z.of_nat j < n)%Z -> nth_error buf j = Some b -> bv_unsigned b <> c) /\ (n <= len)%Z).
  Proof.
    pose proof OK as H. unfold memchr_ok in H.
    destruct (find_byte c (firstn (Z.to_nat n) buf)) as [j|] eqn:FB.
    - left. destruct (find_byte_Some _ _ _ FB) as (Hl & (b & Hn & Hb) & Hmin).
      rewrite firstn_length in Hl.
      rewrite nth_error_firstn in Hn. replace (Nat.ltb j (Z.to_nat n)) with true in Hn by (symmetry; apply Nat.ltb_lt; lia).
      exists j, b. repeat split; try assumption; try lia.
      intros j' b' Hj' Hn'. eapply Hmin; [exact Hj'|]. rewrite nth_error_firstn.
      replace (Nat.ltb j' (Z.to_nat n)) with true by (symmetry; apply Nat.ltb_lt; lia). exact Hn'.
    - right. split; [|exact H]. intros j b Hj Hn. eapply (find_byte_None _ _ FB j). rewrite nth_error_firstn.
      replace (Nat.ltb j (Z.to_nat n)) with true by (symmetry; apply Nat.ltb_lt; lia). exact Hn.
  Qed.

  Lemma readable : forall i, (0 <= i < n)%Z -> NOB i -> exists b, nth_error buf (Z.to_nat i) = Some b.
  Proof.
    intros i Hi HN. destruct (nth_error buf (Z.to_nat i)) as [b|] eqn:E; [exists b; reflexivity|].
    exfalso. apply nth_error_None in E.
    destruct ok_cases as [(j & b & Hj & Hn & Hb & Hmin & _)|(Hall & Hlen)]; [|lia].
    pose proof (nth_error_lt _ _ _ Hn).
    destruct (Nat.lt_ge_cases j (Z.to_nat i)) as [Hlt|Hge]; [|lia].
    exact (HN _ _ Hlt Hn Hb).
  Qed.

  Lemma readable8 : forall i, (0 <= i)%Z -> (i + 8 <= n)%Z -> ((A + i) mod 8 = 0)%Z -> NOB i ->
    (Z.to_nat i + 8 <= length buf)%nat.
  Proof.
    intros i Hi Hi8 Hal HN.
    destruct ok_cases as [(j & b & Hj & Hn & Hb & Hmin & Hsl)|(Hall & Hlen)]; [|lia].
    pose proof (nth_error_lt _ _ _ Hn).
    destruct (Nat.lt_ge_cases j (Z.to_nat i)) as [Hlt|Hge]. { exfalso. exact (HN _ _ Hlt Hn Hb). }
    destruct Hsl as [Hsl|Hsl]; [lia|].
    destruct (Nat.lt_ge_cases j (Z.to_nat i + 8)) as [Hlt8|]; [|lia].
    Z.div_mod_to_equations. lia.
  Qed.

  Lemma res_found : forall i b, (0 <= i < n)%Z -> NOB i -> nth_error buf (Z.to_nat i) = Some b -> bv_unsigned b = c ->
    memchr_res A c n buf = (A + i)%Z.
  Proof.
    intros i b Hi HN Hn Hb. unfold memchr_res.
    rewrite (find_byte_charact c _ (Z.to_nat i) b); [lia| | exact Hb|].
    - rewrite nth_error_firstn. replace (Nat.ltb _ _) with true by (symmetry; apply Nat.ltb_lt; lia). exact Hn.
    - intros j b' Hj Hn'. rewrite nth_error_firstn in Hn'. destruct (Nat.ltb j (Z.to_nat n)); [|discriminate].
      exact (HN _ _ Hj Hn').
  Qed.

  Lemma res_none : NOB n -> memchr_res A c n buf = 0%Z.
  Proof.
    intros HN. unfold memchr_res. rewrite find_byte_None_intro; [reflexivity|].
    intros j b Hn. rewrite nth_error_firstn in Hn. destruct (Nat.ltb_spec0 j (Z.to_nat n)); [|discriminate].
    exact (HN j b ltac:(lia) Hn).
  Qed.

  (**        : the final byte loop.  a0 = A + i, a3 = n - i > 0 remaining. *)
  Lemma memchr_tail : forall (k : nat) (i : Z) (x5 x12 x14 x15 x16 x17 : word),
    Z.to_nat (n - i) = k -> (0 <= i < n)%Z -> NOB i ->
    evt psegs POST (ST (addr! (AddrP.f_memchr + 0xa0)) x5 (Z_to_bv 64 (A + i)) x12 (Z_to_bv 64 (n - i)) x14 x15 x16 x17).
  Proof.
    induction k as [|k IH]; intros i x5 x12 x14 x15 x16 x17 Hk Hi HN; pose proof A_bound as AB; [lia|].
    destruct (readable i Hi HN) as [b Hn]. pose proof (nth_error_lt _ _ _ Hn).
    pose proof (u8ro_read psegs m A buf i b _ BUF Hn ltac:(lia) eq_refl) as RD.
    zstep. zstep. if_cases K; zify_cond K.
    - (* found *) zstep. rewrite <- (res_found i b Hi HN Hn K). finish.
    - zstep. zstep. zstep. if_cases K0; zify_cond K0.
      + replace (n - i + -1)%Z with (n - (i + 1))%Z by lia. replace (A + i + 1)%Z with (A + (i + 1))%Z by lia.
        apply (IH (i + 1)%Z); try lia. eapply NOB_S; eauto; lia.
      + (* exhausted *) zstep. zstep. rewrite <- res_none at 1. { finish. }
        replace n with (i + 1)%Z by lia. eapply NOB_S; eauto; lia.
  Qed.

  (**        : before the final loop; a2 = n - i remaining (any). *)
  Lemma memchr_tail_entry : forall (i : Z) (x5 x13 x14 x15 x16 x17 : word),
    (0 <= i <= n)%Z -> NOB i ->
    evt psegs POST (ST (addr! (AddrP.f_memchr + 0x98)) x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 x15 x16 x17).
  Proof.
    intros i x5 x13 x14 x15 x16 x17 Hi HN; pose proof A_bound as AB.
    zstep. zstep. if_cases K; zify_cond K.
    - zstep. zstep. rewrite <- res_none at 1. { finish. } replace n with i by lia. exact HN.
    - apply (memchr_tail (Z.to_nat (n - i)) i); lia || assumption.
  Qed.

  (**        : the word loop; a0 = A + i aligned, a2 = n - i >= 8, constants in a3 a4 a5 a6. *)
  Lemma memchr_words : forall (k : nat) (i : Z) (x5 x17 : word),
    Z.to_nat (n - i) = k -> (0 <= i)%Z -> (i + 8 <= n)%Z -> ((A + i) mod 8 = 0)%Z -> NOB i ->
    evt psegs POST (ST (addr! (AddrP.f_memchr + 0x74)) x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) (Z_to_bv 64 CMAGIC) (Z_to_bv 64 HIGHS)
                       (Z_to_bv 64 (c * ONES)) (Z_to_bv 64 7) x17).
  Proof.
    induction k as [k IH] using lt_wf_ind; intros i x5 x17 Hk Hi Hi8 Hal HN; pose proof A_bound as AB.
    pose proof (readable8 i Hi Hi8 Hal HN) as HW.
    pose proof (bytes_at_read psegs m A buf i 8 BUF ltac:(lia) HW) as RD.
    set (chunk := firstn 8 (skipn (Z.to_nat i) buf)) in RD.
    assert (CL : length chunk = 8%nat). { subst chunk. rewrite firstn_length, skipn_length. lia. }
    pose proof (le_val_range _ (bytes_ok_map chunk)) as WR. rewrite length_map, CL in WR.
    change (256 ^ Z.of_nat 8)%Z with (2^64)%Z in WR.
    pose proof (le_val_range _ (bytes_ok_xor _ c (bytes_ok_map chunk) ltac:(lia))) as XR. rewrite !length_map, CL in XR.
    change (256 ^ Z.of_nat 8)%Z with (2^64)%Z in XR.
    do 6 zstep.
    rewrite (load8_le_val chunk CL).
    replace (Z.lxor (le_val (map bv_unsigned chunk)) (c * ONES)) with (le_val (map (fun b => Z.lxor b c) (map bv_unsigned chunk))).
    2:{ change ONES with ONES64b. rewrite <- ones_8, <- CL, <- (length_map bv_unsigned). symmetry. apply le_val_xor_bcast; [apply bytes_ok_map| lia]. }
    if_cases K; zify_cond K.
    - (* a byte equal to c in this word:         checks byte i, then the final loop *)
      clear K. destruct (readable i ltac:(lia) HN) as [b Hn].
      pose proof (u8ro_read psegs m A buf i b _ BUF Hn ltac:(lia) eq_refl) as RD1.
      zstep. zstep. zstep. if_cases Kb; zify_cond Kb.
      + zstep. zstep. zstep. if_cases Kz; zify_cond Kz; [|exfalso; lia].
        replace (n - i + -1)%Z with (n - (i + 1))%Z by lia. replace (A + i + 1)%Z with (A + (i + 1))%Z by lia.
        apply (memchr_tail (Z.to_nat (n - (i + 1))) (i + 1)); try lia. eapply NOB_S; eauto; lia.
      + zstep. zstep. rewrite <- (res_found i b ltac:(lia) HN Hn Kb). finish.
    - apply (haszero64_clang _ (bytes_ok_xor _ c (bytes_ok_map chunk) ltac:(lia)) ltac:(rewrite !length_map; exact CL)) in K.
      rewrite In0_xor in K.
      (* hence NOB (i + 8) *)
      assert (HN8 : NOB (i + 8)).
      { intros j b Hj Hn. destruct (Nat.lt_ge_cases j (Z.to_nat i)) as [Hlt|Hge]. { exact (HN _ _ Hlt Hn). }
        intros Hb. apply K. rewrite <- Hb. apply in_map. subst chunk.
        apply nth_error_In with (n := (j - Z.to_nat i)%nat).
        rewrite nth_error_firstn. replace (Nat.ltb _ _) with true by (symmetry; apply Nat.ltb_lt; lia).
        rewrite nth_error_skipn, <- Hn. f_equal. lia. }
      zstep. zstep. zstep. if_cases K8; zify_cond K8.
      + replace (A + i + 8)%Z with (A + (i + 8))%Z by lia. replace (n - i + -8)%Z with (n - (i + 8))%Z by lia.
        apply (IH (Z.to_nat (n - (i + 8)))); try lia; try exact HN8. all: Z.div_mod_to_equations; lia.
      + replace (A + i + 8)%Z with (A + (i + 8))%Z by lia. replace (n - i + -8)%Z with (n - (i + 8))%Z by lia.
        apply (memchr_tail_entry (i + 8)); try lia; exact HN8.
  Qed.

  (**        : after the alignment loop.  a0 = A + i, a2 = n - i, a4 zero iff nothing left;
      either nothing is left or A + i is aligned. *)
  Lemma memchr_mid : forall (i : Z) (x5 x13 x14 x15 x16 x17 : word),
    (0 <= i <= n)%Z -> NOB i -> ((bv_unsigned x14 = 0)%Z <-> i = n) -> (i = n \/ (A + i) mod 8 = 0)%Z ->
    evt psegs POST (ST (addr! (AddrP.f_memchr + 0x44)) x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 x15 x16 x17).
  Proof.
    intros i x5 x13 x14 x15 x16 x17 Hi HN H14 Hal; pose proof A_bound as AB.
    zstep. if_cases K; zify_cond K.
    - (* nothing left *) apply H14 in K. subst i. zstep. zstep. rewrite <- res_none at 1; [finish| exact HN].
    - assert (Hin : (i < n)%Z). { destruct (Z.eq_dec i n) as [E|]; [|lia]. exfalso. apply K. apply H14. exact E. }
      destruct Hal as [|Hal]; [lia|].
      destruct (readable i ltac:(lia) HN) as [b Hn].
      pose proof (u8ro_read psegs m A buf i b _ BUF Hn ltac:(lia) eq_refl) as RD.
      zstep. zstep. if_cases Kb; zify_cond Kb.
      + apply memchr_tail_entry; [lia| exact HN].
      + zstep. zstep. if_cases K8; zify_cond K8.
        * apply memchr_tail_entry; [lia| exact HN].
        * do 7 zstep.
          apply (memchr_words (Z.to_nat (n - i)) i); try lia. exact HN.
  Qed.

  Lemma b2z_word_zero_iff : forall t, bv_unsigned (Z_to_bv 64 (Z.b2z t)) = 0%Z <-> t = false.
  Proof. intros t. rewrite unsigned_lit by (destruct t; cbn; lia). destruct t; cbn; split; intros; first [congruence | lia]. Qed.

  (**        : the alignment loop.  a0 = A + i (unaligned, i < n), a2 = n - i, a5 = A + i + 1, a6 = 1. *)
  Lemma memchr_head : forall (k : nat) (i : Z) (x5 x13 x14 x17 : word),
    Z.to_nat (n - i) = k -> (0 <= i < n)%Z -> NOB i -> ((A + i) mod 8 <> 0)%Z ->
    evt psegs POST (ST (addr! (AddrP.f_memchr + 0x1c)) x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 (Z_to_bv 64 (A + i + 1)) (Z_to_bv 64 1) x17).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_memchr ()) [] "#-YHp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g000OQ!s-$10S11g001NS12g0021S13g002OS14Q!s%1g0034S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<Q!s%'g003YS1=!t>%43S1>g004SS1?g0050S1@Q1;p,2a2O2S1Af4O2O1S1Bf5O3g005ZS1Cg0065S1Dg006QS1Ef5O2g006oS1Ff5Q1AO!sc$Gg007KS1Hf6O1g008ZS1IQ1=Q!uZ$93S1Jg009SS1KQ!tE+0O2S1Lf7!sx$:0S1MQ!uN%NO2Q1EO3O1S1Og00:NS1Pg00;NS1Qg00<Up,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fc!th$p,2a1!v9$p,3bufp,1mOGS1Rg00=eS1Sg00>fS1T!tW7f7p,2t1p,2t2!tc,g00?gS1UQ1;Q1KQ1Lf8O2S1VO2Q!s;&J!v9,1O2S1WQ1M!xr':!xj%XO1S1YO2S1ZO2S1[!sa'?Q1Af8O2O2f6f5Q!t4,V!sj$5O1O2!t7,!s8'S1\f4!vKY2t3p,2t4p,2t5p,2t6OOp,1F!t1-!zx&@MS1]!{71]!s+4!sA/!{M&^O1S1_!s2%`O1!s/%a!s/'bO1S1cO1S1d!s9%!s=%eO2S1f!x6$g00A2S1gQ1<O1S1hp,1mg00ATS1iQ1QO1O7O3pB1000!s+5i203x17pB1120i213x14!s3$1i223x13!s3$2i232x5!s2$3i241i!s1$4S1ji251kpB0125Q11Q!}M-!{|$0Q1Bg00B\S1kO3Q1GQ!|I%Q!{V$C;S1lQ1CQ1DQ1EQ1LO2S1m!s7'KQ1Lg00DNS1ng00DnQ12Q13!|J&oO1S1p!zt%O2S1qO1S1r!|q$EN!w^'!w%&s!s6$:O1S1tO2S1uO2S1v!t6$!tJ+AO2S1wQ1FQ1AQ1u!y]%!sD+!zD$x!sD$ZQ1Y!~k%y!s,%zO2S1{g00EkS1|!um'>!zk&9O2S1}O1S1~Q!uz%!#33%FRS20!t'$}!~e&S2!s>$oS22!si$1!sr%O1Q1n!s]%O1!s?$0g00GT!s9%Q1nf!s>$nf0O1!t-&0f1f0O3g00H1!s1$2O3i261y!wp$6i271x!s1$7S23Q1~Q11Q!t[$f0O2!s?'4Q1}O1g00HTS!xL&!tc%1!uT$1f0!sP%Q1nQ24g00I9S26Q1}Q1}g00IfS27!sS$}O2O<Q1kQ1EQ!s9&EO2S28O<f4O4Q!um$J@S29Q!x5$2:!w='rO2S2;g00JeS2<!s9$!vs$;O2S2=!x[$KGS2>!wp$F!t-$=O2!v7&!v|%2=O2S2?Q2=O3!xA+2=!tQ$!sO'?!#7+$2O2!s[&!t4%<!xs%1g00KaS2@Q1W!xj$S2A!to'WO2!s1'YO2Q1x!|k/S2Bg00LRQ1sQ!z7$2!tt'1sO2S2D!sa'tO2!s?'uO2S2E!sf'F!s/'G!sQ'!s_$Hg00M:S2Ig00MV!t,%f1O3pB0!~2$82Ha!wb$8S2JQ2HQ2I!sf'!t-$K!tt+!sI$Lf1Q27g00N:S2Mg00N`S2N!t='O2Q2DeS2OO1S2PQ2Fp-0!s%%!x{'1g00OAS2Qg00OaS2Rg00PMS2Sg00Q9S2T!sI%QbS2U!sW$kO2S2VQ!s?'RKS2W!s1%S4!s-&US2X!#7d&2YQ!s_$g00T3S2ZQ2ZQ1k!~9$2[O2S2\O3S2]!sK%!sC+2S2^O3!{k$TRS2_!yD$U>S2`Q2RO1!s?$U^S2a!s5$g00V>S2b!sh$b!t;%V\S2c!}+$f2g00W:S2dQ11f3O2S2eO4f1Q!sF&O4g00WXS2f!s5$g00X6S2gg00XZS2h!s;'YES2ig00YdS2jQ2jg00ZDS2kg00ZdS2lQ!sQ&Q2iQ!sG$Q!sB$[HS2m!sB;lS2n!sB:\PS2o!uA%];S2p!}0,qg00]^S2rg00^ES2s!sL%^hS2t!sL$4!wB+uQ!s9&5O2S2vO3S2w!ue$_KS2xO7Q!tM9Q!tH$!sb'^O2S2yg00_kS2zQ2wO4Q2xO7O7Q!uP9!s|Bwg00`RS2{Q2q!sq&g00a9S2|!s]7f5O6S2}!t>$1gQ2jO1Q2g!tFVyQ2z!tA,!srD!uQ:!tr96O6S2~!tOBvQ2rQ2u!tO&S30!tT/!s~97O6S31O8O8O8g00a]!sL,kO2S32g00b?f0f2!~c%c1S33g00cQS34!#5z$!s6$d1f0f2O2Q34O3dg00d]!yg%f1O3O4S35i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#9t$=i2>4__x3!s4$>i2?4__p!sP%?i2@4__p!sP%@i2A4__p!sP%A!#4J4Q!#8l-1?!#;T$S36!#8L&f2Q36!#8i,36!|2$f!#8]$!sI%3Q1EO3Q1Cf6Q1Ff!sC&f8!#B4712<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q1PQ1QQ1RQ1SQ!#H&9A!#H&6!#Fo,LfBO2S37O2S38Q!#GH1BO2O2S39f@f?!sZ,37!#GK-S3:Q1\f>!#G>r!#El$Q!#E_$Q!#EZ,!#9y$fB!vu+5!vu$f5!u$$f6f8f<O9i2B7__arith!y=$Bi2C7__sat20!s7$Ci2D!s7%19!s7$D!s='E!sN&1!s7$Ei2F3z18!s3$Fi2G3H!s3&Gi2H4cstr!s4$Hi2I3Hk!t'%Ii2J2AB!s2$Ji2K3Hal!yp$Ki2L2HN!s2$Li2M2Hi!s2$Mi2N2H!#G$$!sD%!#AL$!zj%!zb%!zZ%4Q10Q1j!zT$!#GL5Q2Zf6!#CG$!#GK,Q1lQ1{g00e<f9f3f2O3g00fPS3;Q1p!s%$=g00fjS3<Q1pO1S3=g00gLS3>Q!#GE&Q1>f:!#;8%gjS3?Q1p!{l%@O3i2O1b!to$OO2Q!s}-Q3=Q!sk2;!tn$3@O!uH%O!{-G:!{-D;O2S3AO2!{',2=O2f9f8!zy-A!#OF0\f7!zv~!zv1f0!v/<=!v/+g00hL!sB0>O!#HI$5g00iTS3B!s;&Q1qO2g00ilQ1Q!t:%L!s\%f?f2g00k1!v7&?O2O1S3Cp,3BUFf1Q1|Q!sm%?!sm&Q1F!#I-%?O2!#GU$3DQ!#J]'3BQ1nQ1Fg00koS3E!sa'24!s,%!#IKCQ26f?f?!#I+$!t^$<Q1qQ1r!#I>&!t@$FO<f0O4Q3DQ!#Ln4@O2S3GO1S3HQ2ZfB!#Kj'!#Ho&3GO2!ug$nfBO1!xU-3S3IQ!#Ly>23Q3HQ24Q3G!uDKQ3GQ3G!u4&3G!uG$!td%!sZ$Kf0!tO,!sa%S3J!ti&!t2&0!t2,2Z!t]$nQ3Jg00lQS3KfB!u?'!v@&!sa%2O<O<f;O4Q3IQ29fCO1!#H`&nfCO1O2Q2:Q2;Q!#LT-CO2S3LO2!#:a/!s7$!v^0LO2S3MQ3L!#:d-L!#LO-3M!#LO8D!#LO%!tD%fE!t91fE!t81fEO2S3NfE!t6,fE!t50N!t52fFO2S3O!sh$AQ2BQ2CQ2GQ2JQ2LQ!#Jj&!sD$!#Hb$Q!#H[%Q!#H6$1O2S3PQ!#G{%!#BDR!#A~?qQ2{Q2v!#A~'Q!#At:3O6!#BA,3QO8Q32Q35!#@r$!#@f$!#@]$!yE$<!s+$?S3R!#?j&!#VA%!#6n$Sf1O!#P?%!uT%T!#>u3?S3Uf0Q1FfLQ1AO2fLfFO3!#;Q$!#:v$!#;5$!#;&&P!#;;%2!s7$Pi2Q3z!#;_%Qi2R3H!s3&R!#;N$!#;G&S5cstr!#;;$S!#;N$!#;G&T2H!s>%T!{&$<Q3CO2O;Q1=Q3<Q2a!#9^%VO1S3Wg00m5S3X!#4z&3C!#N?'4Q3?Q3VQ2QQ1pf2Q2`!s`&Y!y:$3g00n:S3Z!#fA$nXS3[!#8f/@O2S3\O2S3]g00o_S3^Q13Q1_O1S3_g010GS3`Q3_Q1Eg010jS3a!s4%!#3C$bO2S3cO2S3d!#<W%3<!#^c$3eQ3<Q3VQ3eQ!u1+f0!u011<g011]S3fQ1oQ1;g012HS3g!s1%31S3hQ1og013OS3if0O1O4O3S3jO2S3kQ1hi2U2bsn10112700021112U00!t'%!ua'@Q1of4!#Bo$lO2S3m!#<L&S3nQ!v<$!#;M,\Q3c!|n$!sB&1Q3\!y}$=Q!uK8!sa%!z;%o!uV/kQ1h!ti7mO3i2V1z!tQ$VQ3ZQ3W!x603Q3YO3S3pO2Q3W!tG2f0!t$BW1o!t$$W!uP%g014OS3qf3O1!wj'e!v>%!u&%rQ!v-,Q27!sD+!v\03O2!v^%s!#49$!sK+!t#%O2Q3sO3eQ!x8'Q!x3$Q!x-$Q3iQ3p!x&%g015N!sX$6!v`-3]!vV,f0O6!wN&1EO2g016[S3tQ3\!s[$!z|,@!t/$]O2!wv&S3ug017<S3v!x3+6!w|=3u!wrG!uK$!sj=d!sjKg018MS3w!u&%g0192S3x!|Y$;Q3bO3S3yO3S3zg019]Q3]Q3_!s>$!u9'g01:g!tF+z!tF'!ta$j!x'$US3{O5S3|!u+1|Q3sQ3ee!wB$<4S3}!#D~&!#D{8@!#D{CAO2S3~O2S40!#M'2AO2S41O2S42f?f>!|d-~!#M-/43Q1\f=!#E6~!#E6'Q3`Q13Q19O1S44!tU$]!#mB3!#mH'!sA2!#mo-!#i`$45O1S46!s2%7!s,%8!#mL'49!#mY+!s9':Q3aQ44Q4:O2O3S4;g01=@g01=lg01>XS4<!tr&!t&%=!#jy&]!#o&,4>O1S4?O1S4@!sv$!sL$!t=$!s{$AQ3`!s;'6O1S4B!sL&4BO2O3Q3bO5S4C!t%$!sF$DQ1Sg01?8S4EQ1<Q!s+@g01?e!#8#$4F!~X%!w?%2Q4FO4S4G!~m&43!s9&!sK,!x^$H!st'!sd,s7!sd+I!sV-gpO2S4J!tR1!s\-!t/1Q1[O2!sL43s11!sM&O4S4K!t,-raO2S4L!u_7!se&f=!u93s!{8$M!t[69!u9+N!sV'f@O2S4O!u6<5!sY+P!sW&?O2S4Q!sQ5t4!sQ+RO4O4O4Q1h!wn=!s_&Q1\!u640!vB62s8!vA-S!tD,!wF$T!u6<!tc,U!t?&42!t,7t!wo'S4V!u2$!sh+!t/$W!u9>p,2s2!sd+X!t5'0!xX90!sP+Y!z5/!wz$Z!t-<!zy,[!vV'p!#;8/0O2!#Kf%OS4\f4O1S4]!u_8!x@,^!wm%O4!#z]5!~0'dO1S4_!~~+2S4`!#Rt8S4aQ27Q3<Q12Q4!tN$bO1S4cQ3?Q4bQ4;O2S4d!#<~$4cg01@RS4eQ1QQ1fO2Q4dO3d!sh$3Q4<O2S4fQ!#bG%1ATS4gQ4;O1Q4<!sM'<g01BTS4hg01C4S4iQ1!tn$jO1S4k!tD$jg01C`S4lQ!sD$Q4CQ4DO4O2S4m!tW&kg01D@S4n!t,&mO3dg01E1!tg$!uS%!#:c$wQ1;Q40Q3yO3!#:n+{Q4]!#3x$FAS4oQ!t]$GIS4pQ1<Q3=!#qe%4qO2Q4lQ4pQ4qg01H2g01H[Q4=!we$Af0!|8=!s+%!#4a&3:!|>'4HQ4IO4Q4JQ4KO4S4rQ!#30@>!s`+MQ4NO4S4s!s@&AO2S4t!sV'PQ4OQ!}{'S4u!}~4SQ!}$,!|e'39O2S4vQ!|M%S4wQ!|C3!|$'3!~$$YO4S4xQ!{Z,[Q4QQ!zR,O5!zT$!w=%1f!z]&4DO2S4yO3!zC'!sM$mO4!#TK&Q4og01IKS4zQ4aO2S4{f0g01JRQ4{O1O;!#Gg%3[Q4!#Bi$S4|Q!#E?$4h!s/$!z;$}Q4l!s4%f0!|w05!#>P$~O4!sH+Q39Q4~O4S50!#Hx'51!#Hx241!#Hx&!sB&1Q4!#Vb$=Q!t=-Q3o!ss$Q!ss+VQ27!sH042Q3lO4S52!#Xv$4!#q{$Q3tQ41!#EM642!#EM+53Q3v!t[+6!tL353!t&$Q52!#Bs%!tG0|!sC-g01KZS54g01LBS55!te$yO3S56g01LnS57!s9$!#DG-!t806!ss'Q4}eO3Q!#Cq'!y#&!z6/!yd/!yK1!#6l%\f5O1O2Q!#5'1!#4\8Q3`Q!#B:5]!#A}3!s8+`O1O1S5!#Ap+5!#Ap45!#Ap&5!#Ap$5;g01N7S5<Q55!#@~+1]Q1^O1S5=O1S5>!#AT+5!#AT%!sQ-_O1S5?!sI&5?!s}%@Q3bO4S5AQ4DQ1S!|s1!~b/sQ!~20vQ!#=/5!vwD~!vs0S5B!#8{7]Q!#8s+S5CO2S5D!#8v8!{3$!#8c&5;O2S5!#[v%4cQ!#8^$4`O2Q5EO3dQ!#8S&Q4gQ5!#8N/!#81&Q!#8+'!v/$O4O2S5F!#8+&Q4n!s^%5F!#8#$NcS5G!zF$}Q4oQ4z!v`4!s+5!#6y&!|d,KQ1Lf!u\$H!#JG-!#7@:5I!#7@;4Q!#7905J!#79%BO2S5K!x,,!s<$g01O!#4E'O3O2Q!#BJ;!#7J6!u7%3L!~g%L!#7R&5M!#7R;!sX%5H!uR%YO4S5N!y<5g01PI!te1!}=1!x{;O2i2X1tpB012X!~y-4!|@$9!#<Z$!#5d%f0O5!#3&+!zF&!t#9!~>:4!~M4!#Mp4!s;/!s/'5=!{?'O!~M/P!~`3!s$3S5Q!~p'Q!}q%Rg01PfS5Sg01QRS5T!~J&!#M;-!s~$!~e1]!#N%$5UO1!sN-O!sN,13!ts$S5V!}J01]Q4>O1S5WO1S5X!td'YQ3aQ5VQ5Y!td%ZO4S5[!#3T%!vw&33!xF%RDS5\Q1;Q4~Q1[O3S5]!#DX9!vd2a!v09^O2S5_!si7!s]%cO1S5`O1S5!sg+S5bO2S5cn010!s#$20000S5d!#3gFRO2S5e!#3g15DO2Q5e!#3g3R!#3gA[!#3g'f!#3g/RO1Q5f!#3g$S1S5g!|'$!#3d6!~h/5JQ!~?/5L!~'6!}Q/!}07!#@%/6!~6%h!}64f0!}5;!}0$6!x\%Q5]!#BM%5DQ3xQ5V!s2$ZO3O3!s?,4yO3!wP-101Q5dg01T:S5iQ5]Q5CQ5^Q5bQ4D!y{$Z!#o^%5^O2!s1'bO2O9O4!t@$3!#Ik$f0O2S5j!wT&!z2%5h!z2$f0O3!tq$!sA-!un/8O2S5kO2S5l!sV,!#z#-!#51/!s+5!#8-9FO2S5m!#8-E!#8';5K!#8'/!#8$%E!#NU+P!tH1?Q1AfF!#cB%5n!#8'J5n!#7p%!#7mBm!#7m'!y`B9O2S5o!sT%!#7p0!y@$f1Q5_Q!}H3!#{t:i2Y2KbpB112Yf1!x4<7!t=$!#3j$pQ3!#eT$UGS5qQ11!#FG%5lO2S5r!#iV&!sH$cS5sf0!sG&1[O2S5tO2S5u!sj$!#Gh$f0Q5kg01V@S5v!s1%WR!yQ$Q1=Q2Mg01XWS5wg01Y=S5xO3S5yf0Q5yQ5qQ2MQ5wQ2MQ2Mp-0f0g01YcS5zQ2IQ5zi2Z1cn0112Z0003!v/%i2[1e!tJ$[g01Z@S5{Q5xf0O6Q5zg01Z\Q5z!$GA$212Ti2\3Heq!s3$\!#L7$g01[;!#hl$O2dO3O2S5|!#e5%3Q5sQ5kQ!u_%}!u_$Q!vF%5t!v;+Q5s!vy&:O2!|m%~!v211ZQ5vQ1Zg01[W!$Eb$!$#8+F!$#8,3O!#}o$60!$#14Q!$#+$F!$#+$F!$#+KFfF!~m%!{X$!$#+&3FO<f7O4Q60!#~y5GO2S61O1S62Q2ZfI!#~y361O!#~y&I!#~y163!#~yB62Q24Q61!#~yK61Q6!#}m&61!#~y&IO1Q!#~a$IO!#~a@Q3KfI!tz'!#~\'I!#~\'BO4Q63Q29fJ!#~\-J!#~\9JO2S64!#~\164!#}J0!s7$S65Q64!#~\,64!#}M-65!#~\8KO2S66O!#~_,!$#r1f!$#q1fLO2S67f!$#o,f!$#n/67!#~_2M!t,&!#~\8!#~V4!$GU$!#~Q+!#~:YrQ!$FL%YO2S68!$Bn&!s^@68Q2{g01\a!sl$!sf%sO2S69Q1;O3S6:!$El+!#~b9!$?0,!tH$;!xU$Y!$V-%f!#|e$!#}}5!s+$P!s+$Q!s+$!#}d/!s+$!#}[/!s+$TO3O2S6<!#3M/o!$W2$6=!#3M$!{W&C!sH+!$@n%6>!sF&!$@q$f1O3S6?!#]u%6@!s>&1f0O3S6A!sd,2f1O2S6B!sd$S6C!sX%Q6C!sX&3f!}S$D!s>%g01]D!t@%f1n20!#9W&120!#6W&]1m!}>$]i2^1n!s1$^S6E!u/&6!$AI$]!s+$^S6F!#8i%of;O2S6GQ1Z!u1%H!z@'GQ1ZO3S6Ig01]d!#3r+IO2S6JO1S6KfIfH!#:J%6JO2!#:U/!$U%%!#>y0IO2!#>v-Q1\fEg01_;S6L!#5&%6KQ6K!#4l2!}x$MQ6MO!#4[DKQ6M!#4VJJQ6J!#4V&JO2O<S6N!sh&6NO<!#8C+I!$8U3!uA$rO2S6O!#8J;I!#8J$I!#8JKIfI!#8J%I!#8J2:O4S6PQ6O!#8M/64O1S6QQ2ZfL!#8C,65!#8;%L!#8;2R!v^DQQ24!s~$!vcK4Q64!vc'4!#8;&L!#8;'L!#8;EL!tz'!#8;'L!#8;'EO4S6SQ6RQ29fM!#8>-MO!|Q$T!#8A5MO2S6UO2S6V!#8D0U!#8D2!sK$WQ6U!#8D-U!#72/W!#72'S6X!#8G/N!s;%YQ!#8G'OO2S6Z!#8J/O!#8J1!sI$[fO!#8J,O!t>0[!t>-\!s[&PO2S6]Q!#8P=!$8'5!$7y-!$RKBz!$7K+!$6v@!yQ'1f0f0O!$i,$<f0f7O1!#7;q4Q!{W%!xl0!x]+6VQ6XQ!wB%6ZQ6\Q!v>D!vA6!$\v%dQ11f!w7$^!$\Z-S6_!$;[Y3QQ30O7S6`!$:q'6`!$:qG=!tx&1CQ3SQ1Ff0f!$&L$6a!s:$TQ1Ff!t{&bO2S6c!$Ro4f0Q1AfVfP!$:n<!wZYfBO;!s0$Y!s6%!s2-Y!u4$Y!#;$&pQ4<!#HL+!#Ka+Q5u!s@$!#KG,Q!#I7-}!s^0!#I+-~!s^11ZQ!#=H,6=!s^%1!#==06>!s=&IQ6?O1!#=,&d!s7$AO!t&'6B!sM$S6e!#<u&e!sH$D!sY'g01_f!#<n>!te$6!#5r$S6f!tV&6d!wV$6!s+$7S6gQ6H!t#$IO1g01`GfIf<!{Lp3RQ!$@d&V!$@d$!xtxf;!$7G$HQ1KfI!#9Y,1!#nm3!#V\QJO2S6h!sx,S6iO2S6jO2S6k!#VeP!#VU$F!#x+1!s=&I!#Vl:!#I~$lO2S6m!#x<+6n!#VkA6m!#g]&6o!#VnA6hO2S6p!#VqH=!#YW&^O4S6q!#gc-c!#qzV!#q}-!s5$!$4e+O1O1S6rO!#b{26s!#f,%6s!#?'$tQ!#qr-!$3j'1MQ!sd$!#e{+!sA/47!sA,3_!xO'Q!$Dx%!#@2-uO4S6v!#q|/!wE/!v~86k!vk+6qO4S6w!wR%x!#qM9!#du+O2S6y!#daE6tO2S6zO!#da1cO2Q6z!#da26t!#da@!uU$O!z$${O!#da,!s^$6{O3dQ5G!xy$<!#qEbK!#HB-S6|O2S6}O2S6~!#qK870!|_BG!|_9JO2S71!sS'!|b2!#eY$7!#qN$S73!wc$7!#`OB72!#`O=r!|LG>!|L/75!|L-!xb;!#fz%X!#p{%6pQ!$C#'6uO3S76O3S77Q6jg01aXS78Q1<Q77!w=-@!sS$p!#LZ16jQ57!sv$_!sp$Q3vQ!#5?-O6!#q~-!zw&!tt9!~BF!#r21!~W2!s//!s%15XO1S79O1S7:!~a-7;!s3/<O!#3%27=!s95!#}Y$4Q7>!~5$7?!#3</!#}U'1MQ!sd$!#3<+!#~;-!t:$!#3</7;O1S7@!#3?%7@!t'%AO4S7B!#3:;!yu8!|=264Q!${P'O2S7CO!z=/!#3W$!$7x<5`O1S7D!uw+2S7E!#3\E7?O2S7F!#3\16yO2Q7F!#3\27?!#3\@!uw$O4O2S7G!#3\-!s^$7G!#3\>!}BD3r!}B=6~!}B+75O4S7H!vJ+!u{;!|u3l!|u,7AO3O3S7IQ7CQ!|m&I!|m4lO2!wu/Q7C!|m$l!y'$A!|m&!x@/!|m$!$Ri%b6Q6jQ3^Q3_!yo,4>O1S7J!yo'J!yo%KO2S7LO2S7M!vX$=!$4i,g01c=S7NQ1JQ6|Q!#w]2!s%~!s%dX!}f3!s$~!s$&S7OO2!vv%2S7P!$Vk'!$7Z$1JQ6iQ1uO2!#Ii%!}Q+7Nf0!s]&Q!s]+VQ!$^p$!sI'!sf&!t10QO2!yD'jO2S7Rg01c[Q6i!$7r$!t10Q7R!t2+Q!$7I%!sE1g01dk!s4$L!#9K%!sO/7M!s5&54g01eQS7S!yy$!{;+KO3S7TO3S7Ug01f=!sD$_!s>$!t[+7UQ7QQ1<!$7\574!#4{Q6!{a,S7VO2S7W!#4~/7HO4S7X!}]@!$7vH!s2+!s%74?!xm,Y!y$5Z!s95[!#9,&[!}7%\Q5<Q7S!$8707O1S7]O1S7^!#8z,Z!#9=/1MQ5WO1S7_!sI-Y!sI&7KO4S7`!$895!#A6BQ7P!#A7271Q!#@a$Q1hQ!vr+!#EK4!#8m0a!#8mF\O2S7b!#8m17EO2Q7b!#8m3\!#8mA`!#8m'c!#8m/\O1Q7c!#EKnL!#EK/7d!}G%e!#EH9f!w8=r!#EA6KO2S7g!sL'!#~k6LO2S7h!#D%$RO4S7iO!$7sP1KQ7h!|Q/jO2S7k!|Q+S7l!#;O57e!$7s$7m!#EnA?!#En,!su%n!}@'a!#;wD7SQ6}Q7TO3Q7P!$7f$!#:w%gFS7og01hMS7pQ!~Q$!#:S5i2S7qg01iOS7rQ1EQ7jO2!u]%s!$H8'7t!$H80EO2S7u!su+Q7of0Q!v0$!s[,!sX07qQ7r!#7#%7uO2S7v!s4'WO2S7w!tB'xQ!t:&1Q1E!#8L3qQ7r!$$V'7k!vW$1!tD/V!sb&7V!sb8!$rq%!t9%y!s]/!#98/!sQ&Q7V!sR'zO2Q7wQ5vQ7Vg01ilS7{!t3$!#m'&K!#m'3KO!#m'%7|!#m';K!#m'$K!#m'KKfK!#m'%K!#m'2<O4S7}Q7|!#m'/7hO1S7~Q2ZfN!#~H37hO!#~H&N!#m3180!#m3B7~Q24!t-$!#m3I7h!|U$7!wf$h!#m3&N!#m3'NO!#m3DN!tz'!#m3'NO!#m3&GO4S81Q80Q29fO!#m3-O!x3$8!#~N6OO2S83O2S84!#m3/83O!#m30!sK%5Q83!#m3,83!#ks-8!#~Q+S86!#m3/PO2S87O2S88Q!#m6'QO2S89!#m6/Q!tD1!sI%:fQ!#m6,Q!tA0:!tA-;!s[&RO2S8<Q1!$~>>!%<a22QQ2RQ2S!%IU$!%Hc+2[O1S8=O2S8>!sB'\Q2VO3S8?O3Q2_O2!#jg&O3S8@!#jl'!#jM[!$~R94O6S8A!s[<}!s@<!s=:!%C;G!$$+/1O7O7O7S8B!%DrZ!%%TE!%DT'8C!sVBuQ2r!%&+,8DO7S8E!ti,!tR[g01k2S8!#sL$s!v&'uO3S8G!$'H%!#M`+3S8H!$+7G8H!vn2O8!#oiH!s+$?!s+$@!s+$Ai2_4__p4!s4$_!{361Cf2Q1Cf3!|A$Cf4Q1Ff0!$+^&5!#<^$S8I!}|&1Ef!s6$J!%DU$1O2S8KO2S8L!sG+Q1KQ1?!%Dr$S8M!#>K,8N!#8C$8N!t-&!%E/?!%E%/!s+$_f0Q1yQ1wQ1vQ1mfXQ1AfOfRO8!#knp!uk$6Q7vQ5vQ1EQ7{!s+$}Q7|Q!#64/!#5}'84Q86Q!#4_$89Q8;Q!#3[?!$3={!%P=,!$3jF!$2oJ!xE%EO2Q2E!$2du2!$a0&1<Q7xQ7zO3eQ7oQ7uQ7WO2g01kU!s3'O6Q7pg01l_O6!#PC$mdS8OQ!#C=$3S8Pg01nP!s6&!s~,8PQ7z!#P28!s+%!#Gt>!#E^,!#S9$7d!#S9/8Q!#LI3gQ!#Gb$S8RQ1hQ!#E~A!#P@<]!#P73!s>158O1S8S!#Ov38T!s95U!#P1%8U!#4<$Vg01oYQ8O!$UM5!sf$!#O{,E!sA-S!sA&5@O4S8W!#Os/!ue%!vq&!#Ib,!#IQ77s!$IH/S8X!#a_:!uz+b!uA%YO1S8!#Rd'S8[O2S8\!#P$E8VO2S8]!#P$2aO2Q8]!#P$28V!#P$@!ur$O4O2S8^!#P$-!s^$8^!#P$nM!#P$/8_!z6%`!#x$U!{/08_!{/1a!#nc8L!#xD;U!#P;'!x0%b!#YfQU!#8n-!$nN$!#P8%8d!#P858`!#P8$8e!ye1r!$P#2!x{;!#Ov-!#3=%kO3Q7s!$`^0!zH&!sl9Q!$`^M!z}-7]!}I3!s$3S8f!}Y'f!}Y%gQ5SQ!$_~'!#ZT'7^!}R8E!s<'5V!#m?%!s/$!sq%hO4S8i!}c&!uV&!$Y_%\Q1;Q8QQ7uO3S8j!}74!uA$!}&%k!tz,lO2S8m!sS6!}O/nO2S8o!$^j18p!}`GgO2S8q!}`28\O2Q8q!}`4g!}`Bi!}`+r!}`0gO1Q8r!}`$!$^e6!{6/!zO/!z>3!|g/!#Rq&!{5$1!#WV/!$^>P!w]+p!$^0'8\!$^I+8h!$^I,8\!$^I68pQ5iQ8jQ8[Q8lQ8n!$^D%8!#Pk&!x3%s!s4'n!$^G%8jQ33Q!$^=18a!y7$!$^=<!#3Y$!#4a'O!#4a-!#3m-!sm,!$^TdP!#5n0t!#4u$u!#5nct!#5n0v!#5n8O!#5n:87!#5n/!#5kP87!#5k-w!#5k,!#5h6u!#}g@!zM,w!zM:Q!$_'&8mQ!}a3!$_'<`3KalpB112`!$_+7!x{2N!x{@S8x!$O5$28!#T\%1EQ7vO3S8ydS8zQ8y!#]D&v!sD$!$O5%!$_M&!t@7Q!t@4S8{!tC$S8|!xD%}f0O2S8!$\u/1!#^7$6!t23!xq$1EO2S90!$]x-8}!t_/f0!sJ&1!$]q08|Q5vQ8|g020EQ!tV$!#^O+Q!#^O,8:!#^H$92!#^H;QO1Q24!s,%!#^HGQfQ!#^H%Q!#^H2BO4Q92!$]q5RO2S93O1S94Q2ZfT!#^O393O!#^O&T!#^O195!#^OB94Q24Q93!u9KQ93Q93!#4T%93!#^O&T!#^O'TO1O!#^OBT!tz'!#^O'T!#^O'MO4Q95Q29fU!#^L-UO!$]q8UO2S96!$]q196!#]$0!s7$S97Q9!%q5-96!#]'-9!$\_2!t/&VO2S98O2S99!sv$<Q1EfW!$]t1W!t>1fWO2S9:fW!#^@,W!t;0:!t;2fXO!$]t:@!|W,\!#6a/9;!}t%!vB%9;!s1+!|p$9<!v['!}@-^O2S9=!sj/>!sT$!#UW0f2Q2OO1S9?!#S$~{!#Z5%!~f$9@!#S3G9@!#S3S7J!~,%7J!$^y6P!#S;4i2a!%]~%!$Dc$a!s+$!$_2R9A!#4g-8|!#4;%!$^+$Q6EQ6Ff0!#6#2S!#7A8S9CQ!%{B$S9D!yX'C!yX$S9E!#4l+T!#l=3TO!#l=%9F!#4s;!}>$4!s,%!#4sGTf!%`<$1fT!#4s2EO4Q9F!#4s/96O1S9GQ2ZfW!#4i,97!#4a%W!#4a2H!#4aCGQ24!s~$!#4aJ!s%$!#4a%6!#4a&W!#4a'W!#4aEW!tz'!#4a'W!#4a'PO4Q9HQ29fX!#4a-X!#4a9XO2S9I!#4a2I!#4a2IO2S9JQ9I!#4a-I!#3L/J!#4a8YO2S9KO2S9LQ!#4a'Z!#4a1Z!#4a1ZO2S9MfZ!#4a,Z!t;0!%lG2f[O2S9NQ!#4dC_O2S9O!#3{-P!#4g/PO2Q!#4\7a!#5E0Q!#5/%R!#4\0Q!#4U$1!$X+7!#l>-!#fg?!#g_$v!s/'u!$k|&!tM,SO3S9TO3S9UQ2z!sO&!s^+2uO3S9VQ9SO3!$\4G!#gN$S9W!u0&!w+%!%ru$Kf!tH0!yG$Y!v6%!$X[$S9Z!|C/!#f0-S9[f0fbQ1L!$y:%!#5?;!s+$!#54S!tw+Q1LQ1KfT!tW-2!x&,TO2S9\!u</]!#C/'!sb+U!sF/^O!$5O$!#KOT3oO2S9_!$&z89`!#K3Lf0!#G6-!#K/1S9a!#K2%U!#K2:!#>f$b!#K5[98!#K5,9c!#K5@9_!#Yw$9d!#K8D9!#R_:Q8m!#Jw:!#GX$!#9T+U!#9T3U!#9T'e!#9T;U!#9T$U!#9TKUfU!#9T%U!#9T2FO4Q9e!#9T08O1S9fQ2ZfX!#9T-9!#9T%X!#9T2g!#9TCfQ24!s~$!#9TJ8!w~$!#9T$8!#9T&X!#9T'X!#9TEX!tz'!#9T'X!#9T'QO4Q9gQ29fY!#9T-Y!#9T39K!#9J2K!#7d+LQ9K!#9?-K!#8&/L!#9?8ZO2S9hO2S9iQ!#9?'[!#9?1[!sm,Nf[!#95,[!t10!%}G3\O2S9jQ!#95C`O2S9k!#30-l!#95/l!#95:bO!#Q,39m!#92u!#ye'!#8l$nQ2zQ!#yV+!#8SGoQ!#8S/?f0Q9X!#6M%?!#8A&p!#z`-!#8A0qf0fcQ1A!#8A~!y&%Q!#7N$KQ9!$B>-9r!#8'+!sL$1Kf!&]},S9sO2S9!$iB$!#\W^LQ1KfW!t#/uO2S9vO2O2S9w!#\Zb9v!#8N=!#8K%VO!%<S?WO2S9xO2S9y!#8UL9_!#k1&9z!#886w!#\G:7y!#7x%S9{!#7{Mg021PS9|Q9sfUQ9b!#8}3tO2S9}!w$%~!wF0!x8$:0O2Q1\!vZ0:!#<&/!#9,+V!#9,3V!#9,&:1!#9,;V!#9,$V!#9,KVf!$:m$1fV!#9,2GO4S:2Q:1!#900xO1S:3Q2ZfY!#YI4x!}3&n!#6s$!#98,:4!#98B:3Q24!t-$!#98JxQ9x!#98&x!#98&Y!#98'Y!#98EY!tz'!#98'Y!#98'RO4S:5Q:4Q29fZ!#9;-Z!xQ$:6!#9>0hO2S:7!#9A0h!#7p+iQ9h!#9A-h!#86/i!#86'S:8!#9D/[O2S:9O2S::Q!#9D'\O2S:;!#9G/\!ss,jf\!#9G,\!t70j!t7-<!yq&]O2S:!x6%!#9J6!#Ja&:>!#93&Q!#93:c!#934:?!#930S:@!#96K!$608!${b,!#Y<\!#KI'9SO3S:A!$5q&:B!sdA:A!$6y/O7!$4HHS:C!uf&!$|}$!vg&X!#=#$9Xf2O!#\=-!#:C+:D!$}'$df^!$w5/!#:Ekf<g022fS:E!#:O&@Q1;Q9~O!&i&$Q!#Z,$9!$|O$S:FO2g023?S:Gp-0Q:Eg0249S:H!se0!#5q1!#;K%uO2S:IO2S:J!#G~%!t0-:J!t0&Kf0!zl'uQ1AO3S:LQ:Lg024jS:M!tD$LO2S:NO9i2b5lemm!&d<$bg025VS:OQ9}O1Q:EQ:F!v~$t!{j$O2Q!u''Q:HQ:KQ1DQ:!#Us$f0Q!t4$Q:NO9!ss+73S:P!#8&&Q!#5e$!~r0!~c+:7Q:8Q!}Z%:;Q:<Q!|`;:>Q!{i'!&Wm0!$B51W!s+$YQ2^O3S:QQ2V!$Az%S:R!sS&:R!$B-+O3!%,s1!%,i$eO4!&B>}!#@&$!&,=%2S:S!#bn'}!&^|D!$?g+g027S!tSU9n!$8@M9T!%3s/O7S:T!$?>O>!s+$?!wz01CQ8Jf3O2Q8LQ:E!~5$?f2Q1Kf3!#BN,:U!{Q%!#7+&:Uf2O3O2S:V!$>A?!&\J%f0Q1zQ1LfdQ1Af[f^O6!tr$!~hrO2!~9$87!}4's!}4$!~6'JQ:0Q!'$`'g028QS:!zc$!#ef1V!#8S5X!#ei$:Y!sn$X!sn$S:Zg028mS:[!s9$M!y`+1S:\!||j!$?VI!#k=J:\O2!#KjA!#8&%:\!$>hDS:]!wkT3O4!y\'ZQ:Y!#J`+J!wK0W!wK6^!w=&_!sV$=Q11!#x=$3S:`!xT,!#JP'Y!#]:-S:a!sd&b!sY$!#|$$!#X<&!t^%_!y0':9S:c!so,X!#^'0!yY$!'/z%Q1!#R@$S:dO1S:e!sq'aQ1Kg02:ZS:fQ1Ng02;7S:gQ!tT&O2Q:b!#O7%000g02;TS:h!sE'!#B]%!t~%i!#<^+!uT/Z!uT1j!sT&k!sd%:k!t6&!t/+<;S:lQ!sN&!t/$!u0$2S:m!#Bc&N!t/0[!t/1n!t/&o!#>1$:o!#:1%!t/,bS:pQ!sN&Q:d!v%'g!sy,\!sy1q!}E,!sl+=HS:rQ!sA'!sl+!tg/]!sl1s!sQ&s!sl'Q:gQ!s<'!sa2^!#5'-tO2S:u!sN+:cQ1JQ!#ht%S:v!s}&e!tP,!#W%%S:wQ1KQ!xG$!t:$w!xB'1J!s3'S:x!xM,Q:h!s>'Q!x=29R!sU&y!w~&y!w~0Q:l!sI'Q!wn29m!s`&z!wW&z!wW0Q:p!sI'!wR0:?!w;3Q:r!s<+!w60!}D-d!}D6{!sY&{!w>0{!w>0!si-e!si4!w@0!sM'f!sM6!|z'7O!|z&|O1S:}!ty'!sa'g!sa/S:~!wk&7O!tg$~!ss$!wk&!s3'!wh0!s;%!}2&!uZ$;0!}24!t8$h!t80;1!sT&!t+$FQ;!u-%!x2/!sI&Q1F!u;&2S;!$T`$!s7%!t&-iO2S;4!t,/5!t,&6!xW%;6!xW4!sI&Q:|!}'1!sw$j!t{17!tX&!xn0!s<'!sg+!t`/kO2S;8!sj/9!t`&:Q;9!xl/!s?&!sg3l!tP1!$$O$S;<!xj'!'-3%;=!#6U,Y!xY%;>O!#^^'W!x?&1Y!uV$!s\'?O2Q1Z!x:,S;@Q:h!sF,AQ6;Q1y!sC'BQ:l!sC,!|_%Y!#@k%!s4+Z!w1%1Z!w10S;DQ:p!sc,EQ;>!tk&;?!vp-S;FQ:r!sN,G!sN,1ZQ1W!sN,H!s_$!s=%!{n+LftO2S;I!#4/2!sA$uO2S;JQ!#4--;J!#4-,!s3&S;K!{D1!s>&Q!#9E6fvO2S;L!s_&M!{+&M!#483!sI&Q!#9$6fwO2S;N!sj&!#f#%;O!zi5N!#4B4!sg%xO2S;P!#4L6!s<'!#8\3fyO2S;Q!sD%;Q!zI0Q!#47/!sT$zO!#3z'f5Q27Q2MQ!'2e%!#=&%ieS;RO1S;SQ!%PV+!sD&S;Tf=!s\1Y!s\$6;eS;UO1S;V!vz+f8!vd$f8!'<:&;WfE!sc0!#4<%;0eS;XO1S;Y!sc,@!sc%@!sK&S;ZfMQ!tg%[!sL,H!sL%H!tn+\fU!sL&]!sL,P!sL%P!sL+^!#`4'p+01A!#`72!s;%!#`:%;_!#`::!sb'24!s0+!#^4F!sS$!s'$!#]I$!t<&!#`I0qO4Q;_!$:s4p+01BO2S;`O1S;aQ2Zp+01D!#`V3;`O!#`V%!sF&!#>o,3S;b!#`YB;aQ24Q;`!uKKQ;`Q;`!#_j%;`!#`Y%!tJ'3J!tW,O!#`_A!sM$!u--!#`e&!se'!#`h$|O4Q;bQ29p+01E!#`h,!s6&!$,V6!sA%2S;c!#s51;!%%J%!v\,cO2S;dQ;c!#`},;cQ!#Of,;dQ1!#s@5p+01F!#47$!#`w%p+01G!t?1!s9'!tA-!s9&S;e!s0%!tE+!s5$!tG0e!tG2p+01H!t?&!$rY8!x$'!s%:2QQ2Rg02=nS;f!#Wa3!$ry'!s%-8=O1S;gO1S;hO1S;iO1S;jO1S;kO2S;lO3!sm9;jO2S;m!sE,!s<%hO2S;n!s:1gO2S;o!sg,8>O3!s$'Q!tu,!tl';kO1S;pO2S;q!sB&;l!tS3;nO3S;r!sF'oQ!'>{$!#Yo$!#ZS'^!#ZE,;!'AR%!#Z@&!%a32!s+/!'?+%4!%aI%9O2O4f2!%a]/7O2f:!%aZ+!'?D$!sj/!sL$6O2f5!s2&:!sl$3!sF08!sl3O4S;t!#[i~Q11Q16O2S;!#dc&!$w]:<O6O7S;v!$v1C!s=8g02>ZS;w!txV!$AH$OO2S;x!'=W/O6!tZ,!$4wD!#gz%!uh$45O2S;yQ2uO3Q9SO3!$4l'g02?>S;zQ11Q;x!sU&5=O2O3!s3'UO2S;{!$5%'O8S;|!v3YQ!v-]!#?p$}!v-2S;~!v1I;{!$7V+!uc&}!x|'_!uc-1]Q16O1O2S<0!uh/<1!$|$Y3Q!uTBvQ2rQ;}!$FL+!vxZ~!y2O;yQ9T!xt-!v2346!v2%v!uz02!tjD!tH?<0!x'0S<3!suC!yDW;u!y93<4!%%'Z!~v9=O6!xABuQ2rQ!#hL'O7S<5!wcI!%t1%!vA,6!'G-$!s$,!#gFLi2c4__x!%#R$ci2d4__x5!s4$di2e4__x!%kp$ei2f4__x7!s4$fi2g4__x8!s4$gi2h4__x!#nB$hi2i5__x1!#Ai$!'?8$!%$o&!#=5F!#FE'3O2S<7f:O2S<8Q:|Q5z!#Ic%!#M4+Kf6f3O!#V>-!#UX&f;O2f9!#P2,<9Q:d!sj+S<:!sm%f:!#Mp'f;O2S<;f8!#M^,1CQ<7Q1Ff3!#JP&!s_'Q1Kf9!tP$!#]3-Q1KQ<;f5!tG/<!t8,EO3S<=!s6&9!s6$!ta->Q1CfBQ1Ff8!u1$!#A:%f8!#M4,!s+P!#kb6c!s+$!%p}$e!s+$f!s+$g!s+$h!s+$!'d:$!%'U%f0!wW%p+01!#P8$fA!#6i$<?fPfWfOf^fVQ1LfA!#D@%Mf]f@fUf\f<fcfdp+0!#Cx&!'FV$Bi2j!$SA%!%+6$ji2k!s7&7!s7$k!s='l3z2!#mQ$li2m3H!s3&mi2n3z2!{K%ni2o3H!s3&o!#hU9oi2p2H!%|g$pi2q2H!sp%qi2r3H1!s?%ri2s3H1!s@%si2t3H!'HH%ti2u2r!#zm$ui2v2q!s2%vi2w3H24!s3$wi2x3H!$Ue%xi2y3H!'4r%y!sk'z3H!'Ij%zi2{2r!sE%{i2|2q!s2%|!s+$!#jx$Gi2}3H1!v2%}!td'~3H1!uc%~i302r!tp$30i312q!s2%1i323H1!td$32i333H1!td$33i343H1!t9$3!u+%ri353H1!td$35i362!'6B$36i372q!s2%7i382H9!s2$8i392H!x$$39i3:2H!to$3!#3m$qi3;2H!tn$3;i3<1r!s1$<i3=1q!s1$=i3>2H!tk%>i3?2H!tj%?i3@2H!ti%@!sr$!'Sk$TpB012`Q7NQ:^Q7JO2f0!#sV%Tf2O1O3O;Q9c!s;,!#\v+UO2S<@!#\y,<A!sM,!s+$`!s24`!tC0!#~$$8x!%{d$!$iN:8!%|a/!$h_190!%}@-!$hL-91!%}@08|Q!$[V,9!%|Z$Q6fQ6gQ9DQ1IQ9E!%y/[9]O2S<BO2S<C!$;Gc]!#a,$!$;G>S!$;G@TO2S<DO2S<E!$;G'S<F!$LyR<D!$?E,<G!t[%!$Ly:<C!$q0I!so$!$Lv0S<H!$;|&o!%[IY]!%#I5!s8%5UO1O1S<IO!%#F2<J!s95K!%#Y%<KO2O3S<L!%mF/!%Zd-!sd$!%#^+!sA0!&I\$3Q6uO4S<M!&l:6!yiC1KQ9\!'jp%S<NO!&WD<!xG'<HO4S<O!%2S9!%$:,<PO2S<Q!%#\E<LO2S<R!#;t$!%#\+oO2Q<R!%#\2<L!%#\@!u~$O4O2S<S!sx&kQ4n!s^%<S!%2>Zr!}#c<A!}#ET!$Vm;6O2S<T!|u-U!|uP9r!|eA!sR/<A!sR%!|uH!t#$!|u3V!|u&!xk;O!%ow0<BQ76O3S<WQ<N!%ol%<W!z_-!#y3,S<XO2S<Y!sP9!$7n$<B!#D~-O2Q<YQ57Q<B!%z,-!s{/O6g02?aQ11!uX+O1Q<X!|+'K!sQ'!s|/S<ZQ!$,a$<ZQ<Xg02@>Q!$^F+!sQ+3O4O6!%{70!|L&!v=9!%4WB]!#4:9!%?L3!s_04Q7!&yd/S<[!s3/\O1!s$AS<]!#4a&]!#4a$^Q5Sg02@aQ!%zh4!sv$!%hl/18O!&n6,!tK$!%5M+1M!uY6!%}&-!tP%_!%5s%<_!tP%`O4S<a!#5L%!vr&!&n2%2ASS<b!%%R%<EQ1\O3O1S<cQ1fQ8m!%511<!&luF<^O2S<!&lu2<QO2Q<!&lu3<^!#4SAa!#4S'!&lu/!s^$<f!%51;!#4P>!#<D1@!#7|%!#7y>!#3K%!}g'!%5:I<c!%4n%<Q!%5/+<`!%5/,<Q!%5/6<dQ5iQ<cQ<PQ1eQ8l!%5/%<!#kM&1eO2Q8sO9O4!t3$!%4|,!x;,T!x;&!%5%0!sF+9y!sF/!%4ZdXO2S<g!vjE!sx6!#8T61KQ<g!#4}-h!#8dDW!#8d;IO2S<iO!$hS[I!#BX-j!#8qMh!#8qM<j!%4rB!}J6!%4r;3A2K1pB113A!%4q'!xk,b!~H+k!%4J%!yo%!#V[+=!s6-!$In&\O2S<lO3S<mdS<nQ<m!#J?%<l!#I`+<b!%4j29K!#8V$!'A0$1S<p!%4B1!t4%!#Jf,!sj/!w~$!#9F+1S<q!%4Q-<o!tI2f0!sT1r!%4[09KQ5vQ9KQ7{Q9K!$Z3+Y!$Z33YO!#xw%<s!$Z3;YO1Q24!s,%!$Z3GYfY!$Z3%Y!#xh2JO4Q<s!$Z00hO1S<tQ2Zf\!$l:-i!}'$nf\!#xM1<u!#xMB<tQ24!s~$!$Z$JhQ9!%B/&9!%kt'\!$Z$'\O1O!$Z$B\!tz'!$Z$'!#;>$<O<fUO4Q<uQ29f]!$Y}-]O!$~h8]O2S<v!#x51!s7$!#x5-<vO2S<wQ<v!#x5,<v!#vl-<w!#x57f^O2S<xO2S<y!sv$<Q1Ef_!$lO1_!t>1f_O2S<zf_!$Z8,_!t;0z!t;2f`O2S<{!sh$!%kbK!%jsO!%hkD!%gJfQ8G!$N_G8G!%ftk!s+$!%fl68IQ!%f$-8!$1b%8M!%eghf!z=$f`!%egvS<|!#5R19K!#4t0!&yo$g02B1S<~!sQ1!&R8-=0O1S=1!&mV'!%6'$:9!sI/2!#Z%%!#fu$!sJ$=!#ZW$S=!#>f,=2O1S=4!#6=%1!$EY$BLQ=0O1f0O4Q=!#ZO%f0!|J&\O2S=5!#7v'1O3S=6!$:V+!sA,O3S=7O!'{Y,]!#6|,:=!#6u$=8!#6u;]!#6u$]!#6uK]f]!#6u%]!#6u2NO4S=9Q=8!#6x/<xO1S=:Q2Zf`!#6x,<y!#6x%`!#6x1=;!#6xB=:Q24!s~$!#6xI<xQ<!$iz&<!$iz'`!#6x'`!#6xE`!tz'!#6x'`!#6x'YO4S=<Q=;Q29fa!#6{-a!y>%=!#6~5aO2S=>O2S=?!#7%/=>!#7%1!sK%@Q=>!#7%,=>!#5l-=@!#5l'S=A!#7+/bO2S=BO2S=CQ!#7+'cO2S=D!#7//!$1V1!sI%Ef!$1T,f!$1S/=E!tA-!#>#&dO2S=GQ1!&ffR!%5`P9U!$#Q0Q9VQ69!%51O!tV&!uA%1KQ9!$Tt,!s6$Z!#HN$3!#55-f0fj!+Sc$=H!#4hp!tW,:s!tW1!#J1$]O2S=I!ta&!%4W+:u!sS/!${E<!%3mL:v!#J6?^O2S=J!#J98!z,%_O2S=KO2S=L!#JC%S=M!#JFT=K!#JF,=N!#JF,S=O!#JIA9P!#JIM!t&$!#JI+S=P!#JL,!+4z<!#G'$!#6t+^!#Fr3^O!#Fr%=Q!#6{;^!#6{$^!#6{K^f^!#6{%^!#6{2OO4S=RQ=Q!#6{/=KO1S=SQ2Zfa!$@O3=K!yz&n!#4c$!#7'-T!#7'CSQ24!t-$!#7'I=!xD%7Q11!tH$!#7'$a!#7''a!#7'Ea!tz'!#7''a!#7''ZO4S=UQ=TQ29fb!#7'-b!y\%V!#7'/!#5j$W!#6y0!+B2'Q=CQ=B!#6n-B!#5S/C!#5S,!&yk0cO2S=YO2S=ZQ!#6n'dO2S=[!#6n/d!ss,Gfd!#6d,d!t70G!t7-!&yd&eO2S=!&m~?9WQ9[f0fk!%BH2!#4Zl:uQ9>!%Al4!&gS,S=^O2S=!$du$!#XdbQ1Kf`!t&/`O2S=a!zs-!#XyD!%AZ'_O2S=b!#4u>!t+$!x9$d!#4u'e!#4uUc!#4u-fO!#X=6!%AYF!sa$!#Ww7!#4QL_!#4Q,<z!#4J%g!#4J;_!#4J$_!#4JK_f_!#4J%_!#4J2PO4S=hQ=g!#4J0cO1S=iQ2Z!}X$!#4J1c!#4J'b!#4J2j!#4JCiQ24!t-$!#4JJc!wq$!#4J$c!#4J&b!#4J'b!#4JEb!tz'!#4J'!#3~%kO<O<f[O4S=lQ=jQ29fc!#4M-c!sM%m!#4M0YO2S=n!#4M0Y!~v,ZQ=Y!#4M-Y!#3</Z!#3<,o!#4M/dO2S=pO2S=!}n$!#4M$eO2S=r!#4M/e!ss,]fe!#4M,e!t70]!t7-s!#4M%fO2S=tQ!#4M>oQ9qf0fl!%>T2!#B%m?Q1AQ!#40$uQ=N!%>A1!#3E$!$&k$!#4If!#47/S=w!#4FO!s+0!#fA6=w!#f1D`!#f1:=>!sY%!#f-3!%=e7!s`0w!#B#/!%=\/!#3~BfaQ=`f_Q=d!#4z3vO2S=x!{[%y!u^1a!u^/S=zQ!'>w'1>Q=vO1S={fb!#312!sw$|!}$'!'?&C={Q=|!~wKvQ=v!~w'vO2O<!~F,=k!'?&-`!#6]-{!#6]%}!#6];`!#6]$!$[CKf`f!#nr%f`!#6]2QO4S=~Q=}!#6]0>O1S>0Q2Zfc!#6],=!%L+$n!#42$!#6U,>1!vWC>0Q24!s~$!v\K>Q=>!v\'>!#6U&c!#6U'c!#6UEc!tz'!#6U'c!#Cy'\O4S>2Q>1Q29fd!#6R-d!yu$>3!#S~4Q1Kfd!#?/,>4O2S>5!#d61!s7$!y{/>5O2S>6Q>5!#6t,>5!#5c->6!#d67Q1Kfe!t?/!'[9%1!#Ud/fO2S>8!tT38!tT38O2S>9Q>8!tT/8!tT09!tT8fg!tD0fh!#e^1h!t81fhO2S>:f!%B&,f!%B%/>!%s'3iO!'Qy>!&J26!s%'!%791!$\+-8?!$\$$_O2!sM4n!$\j3o!$^4+]Q2V!$\e$S>;!sf8!$^C%iO2S><Q>;!t5;o!s/&8>!sy&!&Sh1!$]s&!$]L6dQ11f4O2f2!$\:+!$\~75!$\~$!sJ+3!$\j-!$\eCl!$PLN31!$RmGs!us$uQ:SO3S>=!$U]+!#iXV>=!%991!$Qx88O6!$VhG!ufP!t::9!$S4Cv!u~0!#\X$:S!%jc$3S>>!v1b>!v11<!uqH8C!$X9e9T!tC'!$V~o:!vpC:SQ2rQ!$cf'!tN/!wOF!s]+!$VrU!s+$c!s+$d!s+$!#onH!#4P+>Q1Cf5!#5R$f4Q1?f3f2O2S>?!#7/-?Q1EO2!'t@$!sZ&!&3o%f1Q1?f4Q:UO2S>@!s[/@!#6U,f1!#6T+<!%>_%f7Q1Kf!%'1,O3Q1Cf<Q1Ff6!'mV&!sO$5f6!$T`E!$TNB!#qv9DQ1EfoO!%-7&!#:y'o!#Fi1!u&+EO3!sR/foO2O2f7!s1$Q1nfqO1f9f8f:f<f=fiO>!#I~,P!#Ix3ai3B3z!$Q}$3!sK%z!s+$!'Q%P!#A]$!#>r/!#>c1=pO2S>A!#N70p!#;>'=qQ=p!#N7-p!#L~/q!#L~+>B!#<n/e!s;%!#kK,fO2S>!#kK0f!sp,tff!#<j,f!t40t!t4-E!#<m%gO2S>!$jx$!#<p$@Q;4!%#n%DQ1EQ;4!s1+1NO2S>!,4z'JQ;8!$\X%!yB/!%WG2;!&1I/;;!%WD:nO!%0V->H!$mI$>I!t+2!%6M-m!sY1J!%2E%!%6:&>HQ!%5{-!sy&O2Q>IO!%,U/!s@&Q!%5h:o!t61K!ti&L!{=%>L!s~&!sw'lQ!sI&Q!%5]:!'>E/S>M!sw&!w<&>!%@J$!%,o-!sI&!%5Z8q!st1O!st&PQ1!%-#/!s?&!%5]8r!sj1!%\C%>RQ>!%-7+5{g02BmS>SQ!sG+TeQ>T!%2:+sO2S>U!%/7%!%2:&;IQ!%20/I!$b~&1J!s3,!wV/!%2|'!%2,,;K!w4%;K!z20Q:l!%2\+!%1p,!%2G$DQ;M!vj4!%2G'!%1[,!%1o&!vP1!%2,31J!%1e';P!v6-Q>S!s?'S>VeQ>VQ;=Q;@Q;AQ;BQ;CQ;DQ;EQ;FQ;GQ;H!sY&!%6B&>WeQ>Wf4Q;UO1Q1yf;Q;RO1!zK4Lp!%,g$S>!%Nb%>Y!zA&Y!v3&S>ZfBQ;X!sc6!sf'BO2S>!%F},!x7&\!sp&\!{3&f3Q2IQ2HfH!%qb$i3C1apB013CQ2HQ2KpB113CfIQ2OO1!%ah^!$vCWwQ2zQ9!$nR&S>]!$yC-!t69!%bxD!%b=Fr!%b=0!'`LP!s/$3!$kL+3S>^!$mB+6c!w{-Kf!}G0_!we&_!+k5$!#5i-!#yb0!$iN%GfY!yC%!$dg$!#;f/i3D2zhpB213!$i[$pp!$dB'33!tR/p+01!$bq->`!tU&`!,YI%e!sf$!$fm%!s+$~!sl$!$dH$!$dZ$!$f9%!s2$!$eB$!$ef%!tD,2!$eD$;!s+$>!s+$?p!$e25!%YA8i3!,3A&!$f#$!sC%!%e<NFQ!%Xz':w!%X[$>aQ:xQ:[Q:wQ:\!#>@?>AQ>BQ!#=:$>DQ>EQ!#<@$!%V>`xQ>a!#b]':y!yV$IQ:`O1!%Dw,!~v&Q1Kfc!#B0-S>b!#3$%c!#>3$1!y6$!%Ui'!sg':y!sE&Q!%Ui-b!sq/!#7s1>b!#7s/!t6&O2Q>c!#<C1b!#7k4!t~+!#Y5$d!tr&e!yl&e!#8%3!sI&!%Bs7Q>7O2S>f!sk&g!#<'%g!#<'4f!#8?4!ub+f!vU1h!#8V6!s<'!%T_7g!sg1i!sQ%>i!sg,gQ!s<'!sa2h!w-5!%GO$;6!w<21J!%L4&S>j!wG1j!wG'1J!s3,!wO0j!wO8;:!vW&!%YK%>k!wD4!sI&!wD3;<!s`&l!w9&l!#<R4<!w96JQ!#C%%S>m!w,8m!w,5>!#>I%>I!vn0I!vn/>L!vZ/!#Aa'!#D5'OQ!#D5'>P!vG&!#AB$!vG2O!#D54>R!v<&R!#Ck4Q!#Ck:>!&=[->n!uj&!%\J%>o!z_5n!#Cd7;!'jb,S>p!sJ%!vQ2p!#CZ7;J!s`/q!sJ%>q!va0!s<&!sZ,L!#>R1Q11!#@TA!%OE7~O!#392!#?a'@O2S>r!z}1r!z}/r!z}7r!z}+>Z!wD-X!zZ8>[!zZ&s!w4&s!w45[!zZ6!tq'CO2S>t!z\8t!z\5!s]+DO2S>!%_T%>u!w-0u!zi/!sW+EO!~O,;SQ;TQ;VQ;WQ;YQ;ZQ;[Q;\Q;]Q!%L>1!'?C3!s;%!$2Q%>v!%L>>!'?I$!s0+!%L>JK!s'$!#je$!t<&!#m]0{O4Q>v!%L>8LO2S>wO1S>x!%JR%!'?b4>wO!%L>,!'?e2>y!#muCxQ24Q>w!uKKQ>wQ>w!#m-%>wO!%L>+N!%L>-!'?kE!sM$!u--!#n%&!se'2O<O<p+01GO4Q>y!%LA%!'?w-!s6&O!%LA9OO2S>z!#lL2!'n+%!v_,zO2S>{Q>z!#[f-z!#UQ->{Q!#lL6p+01!$:T$1!%LA,QO!%LA3!'?t1!s9&S>|!s0%!tE+!s5$!tG0|!tG2p+01RO!%LAbQ!%L<4;qO!%Ka3><O3S>}!#lh2;o!#lT'!%K88p!wY%!sS%!%K2&;m!s/&>}Q:Q!se,!%Jf:!%I-D!%GrD!%E/E!$UO[<0!$UOG<0!%BoQ!%DID!%AoD!#Oy9<3!#OLD!#P\WsQ!#h6%u!$IV$!#Pg'!t>E!%B,D!%@|,!uN;6O!%@h3!#hv_!+Rl$f!s+$g!s+$h!s+$!%@1T<8Q<9!#AE'f7O2Q1Ff7!#=K&!%?A';!#=l'f<!%?t0Q<<Q<=!%>9+>~!#<-&?f8!sw%!#Rl&!#Ri+>~Q1CfCQ1Ff9f:!t9%>!sB%!s+V!%>ZsWO2Q!%>P:W!%>P%=f\fcfdfip+01O!#6#$!#QP$!#T;$j!s+$k!s2-l!s+$m!s+$n!s+$!%=x;!s+$!#Ru$!+Wo$!,^K$!#T1$!,ew$u!s+$v!s+$w!s+$x!s+$y!sJ-!#j&${!s+$!%<{/!s+$!#U,4!#jf$!%<g$!#U9@6!s+$!%;s$!#UE@<!s+$=!s+$!#UQ=!%;]&9R!%;]2<O1O9Q=f!%;[,9P!%;h09=Q1s!s[/!t0$A!s23!s+/!tB%3!+Ms&<k!%:?$!$pC;p!%;\1!{:%!$oy-q!%;a-!$o\/r!%;a09KQ!$b,-!+:[%!$ak'=!$|_$!s4'2!$`n,!s:'!&~B$S?!s7+4!$ah,g02D8!$a;+?0!&q1$Q=6Q=7Q!$_0$!$\E/!$\6'=?Q=AQ!$Zp$=DQ=FQ!$Yl@9WQ9[Q!$W\y:sQ1KQ=!+8v-!#X|'u!v{$!$<P]9O!%89&?1!$IWF=JQ!$Vn2!$V/-!$H;$!$U;/!&bCC!$S\$!$Pi/!$PZ'=WQ=XQ!$OQ$=[Q=\Q!$NWA!$A0%k!$A0~Q1AQ:t!#IC$<x!&Z7-!w]&=!w]ek!%$-_=z!$@S2=bQ!$Mw2!$@-Da!tN%!$@-6!xDD9|Q=^f^Q=L!$@/3uO2S?!'h5$?3Q?1!&VL2=!'FL/Q!$LH$!$IR/!$IC'=nQ=oQ!$H:$=rQ=sQ!$G@@:CQ!&KQ&lffO!+C`rEQ!&KF1?3O!&J</?!$o8$S?4O!&I<0!s[/=y!s[1=!%Ko$S?5!&Jq'=`!&Jq$?6Q?6Q!&Jl$?6O2S?7!&In&Q:OQ?2!&J^$?4Q1D!zU$!&J^4?5!sB$!$yi$f0Q!sy%!sn/P!w|'!wQo!#Bp+!#pWT!$wgC!#FW,!#JvY8AQ8D!sd-!&H4Q!&H--!ww$9p!#D+,1Cf3Q8KO2Q!&G`A?!$,0'lO2flQ1Af?ffO5!zuq!|t]@!#fo+!#a{$iO2Q!$%o-!#g$'i!#g$3!$&'2!$@f>!y@\>]!xn]!--30l!zHU:A!$6W/Q2}!%#4Y!uz/>^!yU%6b!#Wd%!#V}$_f3O3f5O!$~zG!#3M'!wh/m!#kj5EO!-%D&mO2Q1Afmf@fg!&Nv/!z>;!&NvT;Q=N!#FY->!#FDVn0112O01!%?G$f0!+_=$3Ai3F2b!#IL$FOBO!u2%!%[nA!sr9!sJ%!sl%i3G3sf!um$3G!s{%3G!s?%H3HN!tJ%!u\%!+[9;!t4:Y!tz1!t,,i3I2RD!s2$Ii3J1!t,$3Ji3K2Hn!u{$K!t#$O!+Yg$!+Ye'1012!,e,%!t/$[!s+$J!sR$!sX%L!s+$M!s+$!-+RAi3L2IH!t<$!s\%5f0O!%n1$5o").
Qed.

  (** From the entry (a1 not yet reduced to the byte). *)
  Lemma memchr_body :
    evt psegs POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrP.f_memchr) fc None m (seg_rom psegs)).
  Proof.
    pose proof A_bound as AB. pose proof (zr_word a1) as R1. unfold inr64 in R1.
    zstep. replace (Z.land (bv_unsigned a1) 255) with c.
    2:{ change 255%Z with (2^8 - 1)%Z. rewrite zb_land_mask by lia. reflexivity. }
    zstep. zstep. zstep. if_cases Kal; zify_cond Kal.
    - (* A aligned *)
      eapply evt_eq.
      2:{ apply (memchr_mid 0 t0 (Z_to_bv 64 (Z.land A 7)) (Z_to_bv 64 (Z.b2z (0 <? n)%Z)) a5 a6 a7); try lia.
          - apply NOB_0. - rewrite b2z_word_zero_iff, Z.ltb_ge. lia.
          - right. revert Kal. zb_masks. intros Kal. rewrite Z.add_0_r. exact Kal. }
      unfold mkR. rewrite Z_to_bv_plus0, Z.sub_0_r, Z_to_bv_bv_unsigned. reflexivity.
    - zstep. if_cases K0; zify_cond K0.
      + (* n = 0 *)
        eapply evt_eq.
        2:{ apply (memchr_mid 0 t0 (Z_to_bv 64 (Z.land A 7)) (Z_to_bv 64 (Z.b2z (0 <? n)%Z)) a5 a6 a7); try lia.
            - apply NOB_0. - rewrite b2z_word_zero_iff, Z.ltb_ge. lia. }
        unfold mkR. rewrite Z_to_bv_plus0, Z.sub_0_r, Z_to_bv_bv_unsigned. reflexivity.
      + zstep. zstep.
        eapply evt_eq.
        2:{ apply (memchr_head (Z.to_nat n) 0 t0 (Z_to_bv 64 (Z.land A 7)) (Z_to_bv 64 (Z.b2z (0 <? n)%Z)) a7); try lia.
            - apply NOB_0. - revert Kal. zb_masks. intros Kal. rewrite Z.add_0_r. exact Kal. }
        unfold mkR. rewrite Z_to_bv_plus0, Z.sub_0_r, Z_to_bv_bv_unsigned, Z.add_0_r. reflexivity.
  Qed.
End Proofs.

Lemma memchr_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (buf : list byte),
  bytes_at psegs m (bv_unsigned a0) buf ->
  memchr_ok (bv_unsigned a0) (bv_unsigned a1 mod 256) (bv_unsigned a2) buf ->
  mem_inv psegs m ->
  evt psegs (memchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 buf m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_memchr) fc None m (seg_rom psegs)).
Proof. intros until buf. intros BUF OK MI. apply memchr_body; assumption. Qed.
