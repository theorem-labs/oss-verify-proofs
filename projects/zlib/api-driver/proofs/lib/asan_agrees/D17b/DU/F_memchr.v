(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]







































 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_F_memchr () := KReplay.lz_vm "#$;1I47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!u_25Logic2eq00C56Stdlib6ZArith6BinInt1Z6to_nat!sF<3subC!uX@;bv_unsigned!tO83and!tP>2le!v>>Z01!s`>tC;9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b2DU8F_memchr!s^&3NOBC!u68no!v>=6modulo!v^=add!uU@2C9!u9T3Lib4Exec3evtC:!uy\5DUImg5psegs!sm^!vh+;!s,%_post!uMZ6MState2MS!sgZ5Frame3mkR!zuA7Z_to_bv!|gG1K!#3%:6option!x4\8PropExec7seg_romK!#4Z?1!{Vn7A_bound!{A=of!~y$!ur<length!{a=powC4!sC&9micromega;ZifyClasses7rew_iff!sj=max!sjB5mkrel!}p87iff_sym!t,34Znat5Nat2Z7inj!tP$!t3Dapp!sK68ZifyInst@!vL%_!#6N$_eqK!#73:1!t]>9is_nonneg!v1<8max_spec!#8<8or00!tv69SatDivModCZ_mod!t4&!t;C>pow_po!tc'!tA84True!#8/=:pow!sf9!yb,:comparison!sp>7!sL%e!|3<4list02I!uv5:ZM!xF,!s|$!{l$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol!#4Q-!#9[53!#3]@2!u{N1!wCB1I!sFA!w776VarMap1t03!sD@1!sD@!xe7!sD,!tF75Tauto8GFormula08I!wUC7!sQ'!|r7!su%5eK!#Db/!u|3uni!t\?4kind!u`8!t|36!sJF5!sJF4K!ulL1!zE>5PExpr!sI8!st13Op2!tg8!sp24!sIE2K!w,A!t[J!sMJ3!vkF3!y-<8B!sJ&!sH6!|{-CZ!sT$Checker_sou!yc?bool!#J~-!sF81!t@A=!t@0!sR6!|S&4find!#?gm8readable!#K}9x00!uo<!#BV&!}=,5Lists4List9nth_error!#C>C1!#C>Y3Arr<!t5+_l!#A\25Peano2lt!t-^9u8ro_read!sk[Mem2wa!#?U=6inj_lt!sH>8inj_succC4ELinuxProcessSemantics?!s<2>Riscv!sE+=ov!u9$_bytes!#C+78eq_ind_r!#Gjb6v_addi!#In@9bv_!#Qc$K!#TgC1!sqAD!#Ja%_obligation_1!vF;5!v6$7Prelude4zext!t+A:bv_extract!#V>?1!w`K6BvBase@le!wS%_to_wor!yt_3zxb!se^Azext!u['!tc$!#D%<add_0!y:\4StepD!#WM&_!x#'add!wKA6!sK'!xCHsext!{'c9b_add!sp_StepFast<sf_load_goal!ssc;sf_evt_stepK!v+@5Instr5instr06!sRHmsiz!#Sl>!#:e$2K!wLItree!sSQ1!#53Y:fetch!|S%!shY8is_ecall!#=y<prod00I!w:M!#>M=!sr$!#4QBDecodeC:d!s-$_any!ySc?sf_install!zP$K!vKY>machine_result01!v3A3Sem4core00K!sOJ!#7dI9bvmap_setI!#;\Y!u@'state00!w#c7sf_reflC!u^D5alu64!}LHaluop!#AX[!#5#'8alu_addi!#3=M8!v/c8sf_congT!#]T;3fs!#]q<3snd!t}N5!sRG;branch_cond!z#K6bv_eqb!v+k1!#9If!u=&pc!#CS76!#CS$!#`_<!uE]7ZBridgeBinr64!#n2'_lit!sxb5zr!#g0/!x|2!#]3-2!sLH!#q@85False!#7F3!#_+-1!vs89!s_$!vv1N!vv+Nat1N2le!u{b:zr_mod_any!#T#D7!#g\<eqb_eq!#P6m!#ml&tail!#e}A;!#gv%_rev!#Dy<eqb_n!tqp5NOB_S!#LL;trans!#LLfndi!uM<4lan!#IBZ!#q+%A!|b/_wrap!#pRAbv!sL$!#9EM:!#9Ehndi!vnfsltu!#;yD2w!#h`<3b2z!sC=lt!#5Bb6zr_lit!}GE3!~\c!v+%_b2z!yZa6w0!u$%!y%L5!y%hsltu!#=IM:!vNb;zr_lan!#9t$!#3Ol:!#5B%mid!$#r8iff!s?,7!#5M%9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&>iff_Tran!#{@$!t9??eq_proper_proxy!u|nAb2z_word_zero!#xo?6ltb_ge!#epE9!#w78or02!#@X;sym!y>b<zb!y>%mask!#:1<div_mo!#Am=mul!sC=di!#;4<=mod_pos!#~'A!sM$neg!sM25!vi$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#hK?!#sb/!#k#F7!#5bD5!#~K8f_equa!ve=9add_assoc!#IES2!#Jh;4negb!t^85proj!#ka+4Bool!s'$=negb_true!{`$!z>Y9LiaTuning9zify_done!t:6>!t:$f!#E5$ff".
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
    evt psegs POST (ST (addr! (AddrU.f_memchr + 0xa0)) x5 (Z_to_bv 64 (A + i)) x12 (Z_to_bv 64 (n - i)) x14 x15 x16 x17).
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
    evt psegs POST (ST (addr! (AddrU.f_memchr + 0x98)) x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 x15 x16 x17).
  Proof.
    intros i x5 x13 x14 x15 x16 x17 Hi HN; pose proof A_bound as AB.
    zstep. zstep. if_cases K; zify_cond K.
    - zstep. zstep. rewrite <- res_none at 1. { finish. } replace n with i by lia. exact HN.
    - apply (memchr_tail (Z.to_nat (n - i)) i); lia || assumption.
  Qed.

  (**        : the word loop; a0 = A + i aligned, a2 = n - i >= 8, constants in a3 a4 a5 a6. *)
  Lemma memchr_words : forall (k : nat) (i : Z) (x5 x17 : word),
    Z.to_nat (n - i) = k -> (0 <= i)%Z -> (i + 8 <= n)%Z -> ((A + i) mod 8 = 0)%Z -> NOB i ->
    evt psegs POST (ST (addr! (AddrU.f_memchr + 0x74)) x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) (Z_to_bv 64 CMAGIC) (Z_to_bv 64 HIGHS)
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
    evt psegs POST (ST (addr! (AddrU.f_memchr + 0x44)) x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 x15 x16 x17).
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
    evt psegs POST (ST (addr! (AddrU.f_memchr + 0x1c)) x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 (Z_to_bv 64 (A + i + 1)) (Z_to_bv 64 1) x17).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_memchr ()) [] "#-YYp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g000OQ!s-$10S11g001NS12g0021S13g002OS14Q!s%1g0034S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<Q!s%'g003YS1=!t>%43S1>g004SS1?g0050S1@Q1;p,2a2O2S1Af4O2O1S1Bf5O3g005ZS1Cg0065S1Dg006QS1Ef5O2g006oS1Ff5Q1AO!sc$Gg007KS1Hf6O1g008ZS1IQ1=Q!uZ$93S1Jg009SS1KQ!tE+0O2S1Lf7!sx$:0S1MQ!uN%NO2Q1EO3O1S1Og00:NS1Pg00;NS1Qg00<Up,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fc!th$p,2a1!v9$p,3bufp,1mOGS1Rg00=eS1Sg00>fS1T!tW7f7p,2t1p,2t2!tc,g00?gS1UQ1;Q1KQ1Lf8O2S1VO2Q!s;&J!v9,1O2S1WQ1M!xr':!xj%XO1S1YO2S1ZO2S1[!sa'?Q1Af8O2O2f6f5Q!t4,V!sj$5O1O2!t7,!s8'S1\f4!vKY2t3p,2t4p,2t5p,2t6OOp,1F!t1-!z{,@MS1]!s4$]!s%'4!s+'4!s8-!s2%!{M&^O1S1_O1!s$'S1`!s1,a!s,%b!s8,cO2S1d!x0$g00A2S1eQ1<O1S1!x'$g00ATS1gQ1QO1O7O3pB1000!s+5i203x17pB1120i213x14!s3$1i223x13!s3$2i232x5!s2$3i241i!s1$4S1hi251kpB0125Q11Q!}G-!{v$0Q1Bg00B\S1iO3Q1GQ!|C%Q!{P$C;S1jQ1CQ1DQ1EQ1LO2S1k!s7'KQ1Lg00DNS1lg00DnQ12Q13!|D&mO1S1n!zn%O2S1oO1S1p!|k$EN!wX'!v{&q!s6$:O1S1rO2S1sO2S1t!t6$!tJ+AO2S1uQ1FQ1AQ1s!yW%!sD+!z>$v!sD$ZQ1Y!~e%w!s,%xO2S1yg00EkS1z!um'>!ze&9O2S1{O1S1|Q!uz%!#3,%FRS1}!t'${!~_&S1~g00FoS20!si$1!sr%O1Q1l!s]%O1!s?$0g00GT!s9%Q1lf!s>$lf0O1!t-&0f1f0O3g00H1!s1$2O3i261y!wp$6i271x!s1$7S21Q1|!sn$}Q1Ef0O2!s?'2Q1{O1g00HTS23!sI$!tc%1!uT$1f0!sP%Q1lQ22g00I9S24Q1{Q1{g00IfS!y&&{O2O<Q1iQ1EQ!s9&EO2S26O<f4O4Q!um$J@S27Q!x5$28!w='pO2S29g00JeS2:!s9$!vs$;O2S2;!x[$KGS2<!wp$F!t-$;O2!v7'}!s7'S2=Q2;O3!xA+2;!tQ$!sO&2=!#6~$!xa$}!t4,<!s8%1g00KaS2>Q1W!xj$S2?!to'WO2!s1'YO2Q1v!|k/S2@g00LRQ1qQ!z7$2A!tt&1qO2S2B!sa'rO2!s?'sO2S2C!sf'D!s/'E!sQ'!s_$Fg00M:S2Gg00MV!t,%f1O3pB0!~2$82Ha!wb$8S2HQ2FQ2G!sf'!t-$I!tt+!sI$Jf1Q25g00N:S2Kg00N`S2L!t='O2Q2BeS2MO1S2NQ2Dp-0!s%%!x{'1g00OAS2Og00OaS2Pg00PMS2Qg00Q9S2R!sI%QbS2S!sW$iO2S2TQ!s?'RKS2U!s1%S4!s-&US2V!#7^&2WQ!s_$g00T3S2XQ2XQ1i!~9$2!wU$ZO3S2[!sK%!sC+2S2\O3!{k$TRS2]!yD$U>S2^Q2PO1!s?$U^S2_!s5$g00V>S2`!sh$`!t;%V\S2a!}+$f2g00W:S2bQ11f3O2S2cO4f1Q!sF&O4g00WXS2d!s5$g00X6S2eg00XZS2f!s;'YES2gg00YdS2hQ2hg00ZDS2ig00ZdS2jQ!sQ&Q2gQ!sG$Q!sB$[HS2k!sB;lS2l!sB:\PS2m!uA%];S2n!}0,og00]^S2pg00^ES2q!sL%^hS2r!sL$4!wB+sQ!s9&5O2S2tO3S2u!ue$_KS2vO7Q!tM9Q!tH$!sb'^O2S2wg00_kS2xQ2uO4Q2vO7O7Q!uP9!s|Bug00`RS2yQ2o!sq&g00a9S2z!s]7f5O6S2{!t>$1eQ2hO1Q2e!tFVwQ2x!tA,!srD!uQ:!tr96O6S2|!tOBtQ2pQ2s!tO&S2}!tT/!s~97O6S2~O8O8O8g00a]!sL,iO2S30g00b?f0f2!~c%c1S31g00cQS32!#5z$!s6$d1f0f2O2Q32O3dg00d]!yg%f1O3O4S33i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#9t$=i2>4__x3!s4$>i2?4__p!sP%?i2@4__p!sP%@i2A4__p!sP%A!#4J4Q!#8l-1?!#;T$S34!#8L&f2Q34!#8i,34!|2$f!#8]%!sI$3Q1EO3Q1Cf6Q1Ff!sC&f8!#B4712<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q1PQ1QQ1RQ1SQ!#G|9A!#G|6!#Fi,LfBO2S35O2S36Q!#GB1BO2O2S37f@f?!sZ,35!#GE-S38Q1\f>!#G8r!#El$Q!#E_$Q!#EZ,!#9y$fB!vu+5!vu$f5!u$$f6f8f<O9i2B7__arith!y=$Bi2C7__sat20!s7$Ci2D!s7%19!s7$D!s='E!sN&1!s7$Ei2F3z18!s3$Fi2G3H!s3&Gi2H4cstr!s4$Hi2I3Hk!t'%Ii2J2AB!s2$Ji2K3Hal!yp$Ki2L2HN!s2$Li2M2Hi!s2$Mi2N2H!#G$$!sD%!#AL$!zj%!zb%!zZ%4Q10Q1h!zT$!#GL5Q2Xf6!#CG$!#GK,Q1jQ1yg00e<f9f3f2O3g00fPS39Q1n!s%$=g00fjS3:Q1nO1S3;g00gLS3<Q!#GE&Q1>f:!#;8%gjS3=Q1n!{l%>O3i2O1b!to$OO2Q!s}-Q3;Q!sk2;!tn$3>O!uH%O!{-G:!{-D;O2S3?O2!{',2;O2f9f8!zy-?!#O@0\f7!zv~!zv1f0!v/<=!v/+g00hL!sB0>O!#HI$5g00iTS3@!s;&Q1oO2g00ilQ1Q!t:%L!s\%f?f2g00k1!v7&?O2O1S3Ap,3BUFf1Q1zQ!sm%?!sm&Q1F!#I-%!v^$pO2S3BQ!#J]'3@Q1lQ1Fg00koS3C!sa'22!s,%!#IKCQ24f?f?!#I+$!t^$<Q1oQ1p!#I>&!t@$DO<f0O4Q3BQ!#Ln4@O2S3EO1S3FQ2XfB!#Kj'!#Ho&3EO2!ug$lfBO1!xU-3S3GQ!#Ly>21Q3FQ22Q3E!uDKQ3EQ3!#KL&3E!uG$!td%!sZ$Kf0!tO,!sa%S3H!ti&!t2&!t_+!#EA$lQ1lQ3Hg00lQS3IfB!u?'!v@&!sa%2O<O<f;O4Q3GQ27fCO1!#H`&lfCO1O2Q28Q29Q!#LT-CO2S3JO2!#:a/!s7$!v^0JO2S3KQ3J!#:d-J!#LO-3K!#LO8D!#LO%!tD%fE!t91fE!t81fEO2S3LfE!t6,fE!t50L!t52fFO2S3M!t0$?Q2@Q2AQ2EQ2HQ2JQ!#Jj&!sD$!#Hb$Q!#H[%Q!#H6$1O2S3NQ!#G{%!#BDR!#A~?oQ2yQ2t!#A~&3O!#At:3O6!#BA,3OO8Q30Q33!#@r$!#@f$!#@]$!yE$<!s+$?S3P!#?j&!#VA%!#6n$Qf1O!#P?%!uT%R!#>u3?S3Sf0Q1FfLQ1AO2fLfFO!t=%!#:5$E!#;5$!#;&&P!#;;%2!s7$Pi2Q3z!#;_%Qi2R3H!s3&R!#;N$!#;G&S5cstr!#;;$S!#;N$!#;G&T2H!s>%T!{&$<Q3AO2O;Q1=Q3:Q2_!#9^%TO1S3Ug00m5S3V!#4z&3A!#N?'4Q3=Q3TQ2OQ1nf2Q2^!s`&W!y:$3g00n:S3X!#f;$nXS3Y!#8f/@O2S3ZO2S3[g00o_S3\Q13Q1_O1S3]g010GS3^Q3]Q1Eg010jS3_!s4%!#3C$`O2S3aO2S3b!#<W%3:!#^c$3cQ3:Q3TQ3cQ!u1+f0!u011<g011]S3dQ1mQ1;g012HS3e!s1%31S3fQ1mg013OS3gf0O1O4O3S3hO2S3iQ1fi2U2bsn10112700021112U00!t'%!ua'@Q1mf4!#Bo$jO2S3k!#<L&S3lQ!v<$!#;M,ZQ3a!|n$!sB&1Q3Z!y}$=Q!uK8!sa%!z;%m!uV/iQ1f!ti7kO3i2V1z!tQ$VQ3XQ3U!x603Q3WO3S3nO2Q3U!tG2f0!t$BW1o!t$$W!uP%g014OS3of3O1!wj'c!v>%!u&%pQ!v-,Q25!sD+!v\03O2!v^%q!#49$!sK+!t#%O2Q3qO3eQ!x8'Q!x3$Q!x-$Q3gQ3n!x&%g015N!sX$6!v`-3[!vV,f0O6!wN&1EO2g016[S3rQ3Z!s[$!z|,@!t/$[O2!wv&S3sg017<S3t!x3+6!w|=3s!wrG!uK$!sj=b!sjKg018MS3u!u&%g0192S3v!|Y$;Q3`O3S3wO3S3xg019]Q3[Q3]!s>$!u9'g01:g!tF+x!tF'!ta$h!x'$US3yO5S3z!u+1zQ3qQ3ce!wB$<4S3{!#D~&!#D{8@!#D{CAO2S3|O2S3}!#M'2!sA$~O2S40f?f>!|d-|!#M-/41Q1\f=!#E6~!#E6'Q3^Q13Q19O1S42!tU$!#m6-!s%/]!sA4!#mo-!#i`$43O1S44!s2%!s9&6!#mL'47!s1'!s9,8Q3_Q42Q48O2O3S49g01=@g01=lg01>XS4:!tr&!t&%!#oS']!#n|,4<O1S4=O1S4>!sv$!sL$!t=$!s{$?Q3^!s;'4O1S4@!sL&4@O2O3Q3`O5S4A!t%$6O1S4BQ1Sg01?8S4CQ1<Q!s+@g01?!#od%4D!~X%!w?%2Q4DO4S4E!~m&41!s9&!sK,!x^$F!st'!sd,s7!sd+G!sV-gpO2S4H!tR1!s\-3!t/0Q1[O2!sL43s1!tV'O4S4I!t,-raO2S4J!u_7!se&f=!u93s1O2S4K!t[69!u9+L!sV'f@O2S4M!u6<5!sY+N!sW&?O2S4O!sQ5t4!sQ+PO4O4O4Q1f!wn=!s_&Q1\!u640!vB62s8!vA-Q!tD,!wF$R!u6<!tc,S!t?&4!t,8t!wo'S4T!u2$!sh+!t/$U!u9>p,2s2!sd+V!t5&3}!xX90!sP+W!z5/!wz$X!t-<!zy,Y!vV'n!#;8/0O2!#Kf%OS4Zf!|b$!z&72t!x@,\!wm%O4!#zW7]Q!#yU+O2S4]!#Rl8S4^Q25Q3:Q12Q42O1S4_O1S4`Q3=Q4_Q49O2S4a!#<v$4`g01@RS4bQ1QQ1dO2Q4aO3d!sh$1Q4:O2S4cQ!#b?%1ATS4dQ49O!sA$!sM&:g01BTS4eg01C4S4fQ1!tn$gO1S4h!tD$gg01C`S4iQ!sD$Q4AQ4BO4O2S4j!tW&hg01D@S4k!t,&jO3dg01E1!tg$!uS%!#:[$!#;K$}Q3wO3!#:f+yQ4[!#3p$FAS4lQ!t]$GIS4m!xk$;!#q]%4nO2Q4iQ4mQ4ng01H2g01H[Q4;!w]$?f0!|0=!s+%!#4Y&3!{f'Q4FQ4GO4Q4HQ4IO4S4oQ!#3$@>!s`+KQ4LO4S4p!s@&AO2S4q!sV'NQ4MQ!}s'S4r!}v4QQ!|x,!|]'37O2S4sQ!|E%S4tQ!|;3!{x+!{'$WO4S4uQ!{R,YQ4OQ!zJ,O5!zL$!w=%1d!zU&4BO2S4vO3!zC'!sM$mO4!#TC&Q4lg01IKS4wQ4^O2S4xf0g01JRQ4xO1O;!#G_%3YQ40Q3aO2S4yQ!#E7$4e!s/$<O2S4zQ4i!s4%f0!|o05!#>H${O4!sH+Q37Q4{O4S4|!#Hp'4}!#Hp3~!#Hp&!sB&1Q3~!#Hp%!t=-Q3m!ss$Q!ss+VQ25!sH040Q3jO4S4~!#Xn$3~!#Sr$3rQ3~!#EE640!#EE+50Q3t!t[+6!tL35!t&%Q4~!#Bk%!tG0y!sC-g01KZS51g01LBS52!te$wO3S53g01LnS54!s9$!#D?-!t803!ss'Q4zeO3Q!#Ci'!y#&!z6/!yd/!yK1!#7s%Zf5O1O2Q!#4{1!#4\8Q3^Q!#B25]!#Au3!#BM1!$0T'S55!s1,6O!#Ar257!#Ar%57O2O3S58g01N7S59Q52!#A$+1]Q1^O1S5:O1S5;!#AV+!sy$2O3!sQ-_O1S5<!sI&5<!s}%=Q3`O4S5>Q4BQ1S!|}1!~l/pQ!~<0sQ!#=15!w%D{!v}0S5?!$4V8!vZ'aO1S5@O1S5A!v7,BO2S5C!#988!{M$!#8}&58O2S5D!#8}&Q!#8x$4]O2Q5DO3dQ!#8m&Q4dQ58!#8h-!#8K&Q!#8F'!v?$O4O2S5!#]&%4hQ4k!s^%5E!#8A$NcS5F!z`$zQ4lQ4w!vp4!s+5!#7;&!|~,KQ1LfCO2S5G!#JY-!#7Z:5H!#7Z;4O!#7S05I!#7S%!vb$!s[+!#Bm%g01OlQ!#4_%O3O2Q!#B\;!#7d6!u7%3J!#3%$K!#7l&5L!#7l;!sX%5G!uR%WO4S5M!yL5g01PI!te1!}W1!x{;O2i2X1tpB012X!#3;,1!|P$7!#<t$!#5~%f0O5!#3D+!zV&!t#9!~X:!$<'4!~[5!$<a1!s/$5:!{?'N!~]/O!~p3!s$3S5P!#3$&P!~%%Qg01PfS5Rg01QRS5S!~Z&!#MM-!s~$!~u1]!#N;$5TO1!sN-N!sN,13!ts$S5U!#CY0]Q4<O1S5VO1S5W!td'XQ3_Q5UQ5X!td%YO4S5Z!#3d%!vw&31!xF%RDS5[Q1;Q4{Q1[O3S5\!#Dj6]!s/4`!t:%]!v35^O2S5_!sl6!#3I-`O2S5an010!s#$20000S5b!#3ZFQO2S5c!#3Z15CO2Q5c!#3Z3Q!#3ZAZ!#3Z'd!#3Z/QO1Q5d!#3Z$S1S5e!{v$!#3W6!~[/5IQ!~2/5K!}v6!}D/!|{7!#@6/6!~%%f!}%4f0!}$;!|{$6!xO%Q5\!#BZ%5CQ3vQ5!~M%YO3O3!s?,4vO3!wP-101Q5bg01T:S5gQ5\Q5BQ5^Q5`Q4B!yn$Y!#oc%5^O2!s1'`O2O9O4!t@$1!#Ix$f0O2S5h!wT&!y}%5f!y}$f0O3!tq$!sA-!un/8O2S5iO2S5j!sV,!#z+-!#4|/!s+5!#7y9FO2S5k!#7yE!#7v;5J!#7v/!#7s%E!#NZ+N!tH1?Q1AfF!#cG%5l!#7vJ5l!#7c%!#7`Bk!#7`'!y`B9O2S5m!sT%!#7c0!y@$f1Q5_Q!}H3!#{y:i2Y2KbpB112Yf!x4=7!t=$!#3]$nQ32O3g01UGS5oQ11!#FT%5jO2S5p!#i[&1g01UcS5qf0!sG&1[O2S5rO2S5s!sj$!#Gu$f0Q5ig01V@S5t!s1%WR!yQ$Q1=Q2Kg01XWS5ug01Y=S5vO3S5wf0Q5wQ5oQ2KQ5uQ2KQ2Kp-0f0g01YcS5xQ2GQ5xi2Z1cn0112Z0003!v/%i2[1e!tJ$[g01Z@S5yQ5vf0O6Q5xg01Z\Q5x!$GF$212Ti2\3Heq!s3$\!#LD$g01[;!#hq$O2dO3O2S5z!#e:%1Q5qQ5iQ!u_%{!u_$Q!vF%5r!v;+Q5q!vy&:O2!|m%|!v211ZQ5tQ1Zg01[W!$Eg$!$#=+F!$#=,3M!#}t$5}!$#64Q!$#1$F!$#1$F!$#1KFfF!~m%!{X$!$#1&3DO<f7O4Q5}!#~~5GO2S5~O1S60Q2XfI!#~~35!#M6%1lfI!#~~161!#~~B60Q22Q5~!#~~K5~Q5~!#5&&~!#~~&IO1Q!#~f$IO!#~f@Q3IfI!tz'!#~a'I!#~a'BO4Q61Q27fJ!#~a-J!#~a9JO2S62!#~a162!#}O0!s7$S63Q62!#~a,62!#}R-63!#~a8KO2S64O!#~d,L!#~d1L!t;1fLO2S65fL!#~d,L!t805!#~d2M!t,&!#~a8!#~[4!$GZ$!#~V+!#~?YpQ!$FQ%YO2S66!$Bs&!s^@66Q2yg01\a!sl$!sf%qO2S67Q1;O3S68!$Eq+!#~g9!$?5,!tH$9!xU$Y!$V3%f!#|j$!#~&5!s+$P!s+$Q!s+$!#}i/!s+$!#}`/!s+$TO3O2S6:!#3M/m!$W7$6;!#3M$!{W&C!sH+!$@s%6<!sF&!$@v$f1O3S6=!#^&%6>!s>&1f0O3S6?!sd,2f1O2S6@!sd$S6A!sX%Q6A!sX&3f!s>$B!s>%g01]D!t@%f1n20!#9W&120!#6W&]1m!}>$]i2^1n!s1$^S6C!u/&6!$AZ$]!s+$^S6D!#8i%mf;O2S6EQ1Z!u1%F!z@'EQ1ZO3S6Gg01]d!#3r+IO2S6HO1S6IfIfH!#:J%6HO2!#:U/!$U-%!#>y0IO2!#>v-Q1\fEg01_;S6J!#5&%6IQ6I!#4l16HO2S6KQ6KO3!#4[CIQ6K!#4VI6HQ6H!#3g%6HO2O<S6L!sh&6LO<!#8C+I!$8Z3!uA$pO2S6M!#8J;I!#8J$I!#8JKIfI!#8J%I!#8J2:O4S6NQ6M!#8M/62O1S6OQ2XfL!#8C,63!#8;%L!#8;2P!v^DOQ22!s~$!vcK2Q6!#F?&62!#8;&L!#8;'L!#8;EL!tz'!#8;'L!#8;'EO4S6QQ6PQ27fM!#8>-MO!|Q$R!#8A5MO2S6SO2S6T!#8D0S!#8D2!sK$UQ6S!#8D-S!#72/U!#72'S6V!#8G/N!s;%WQ!#8G'OO2S6X!#8J/O!#8J1!sI$YfO!#8J,O!t>0Y!t>-Z!s[&PO2S6[Q!#8P=!$805!$7~-!$RPBx!$7P+!$6{@!yQ'1f0f0O!$i2$<f0f7O1!#7;q4Q!{W%!xl0!x]+6TQ6VQ!wB%6XQ6ZQ!v>D!$;K6!$\{$bQ11f!w7$\!$\_-S6]!$;`Y3OQ2}O7S6^!$:v'6^!$:vG!y@%1Q1CQ3QQ1Ff0f!$&Q$6_!s:$RQ1Ff!t{&`O2S6a!$Rt4f0Q1AfVfP!$:s<!wZYfBO;!s0$Y!s6%!s2-Y!u4$Y!#;$&nQ4:!#HL+!#Ka+Q5s!s@$!#KG,Q!#I7-{!s^0!#I+-|!s^11ZQ!#=H,6;!s^%1!#==06<!s=&IQ6=O1!#=,&b!s7$?O!t&'6@!sM$S6c!#<u&c!sH$B!sY'g01_f!#<n>!te$6!#5r$S6d!tV&6!#OE$6!s+$7S6eQ6F!t#$GO1g01`GfIf<!{Lp3PQ!$@i&V!$@i$!xtxf;!$7L$HQ1KfI!#9Y,1!#nz3!#V\QJO2S6f!sx,S6gO2S6hO2S6i!#VeP!#VU$F!#x91!s=&I!#Vl:!#I~$jO2S6k!#xI+6l!#VkA6k!#gP&6m!#VnA6fO2S6n!#VqH=!#YW&\O4S6o!#gV-a!#r/V!#r2-!s5$4!#qk/S6pO!#bk26q!#ex%6q!#?'$rQ!#qu-!$3o'1MQ!sd$!#en+!sA/45!sA,3]!xO'Q!$D}%!#@2-sO4S6t!#r#/!wE/!v~86i!vk+6oO4S6u!wR%v!#qP:]Q5@O1S6w!u_+2S6x!#diE6rO2S6yO!#di1aO2Q6y!#di26r!#di@!u]$O4O2S6zO!#di,!s^$6zO3dQ5F!y%$<!#q@bK!#HJ-S6{O2S6|O2S6}!#qF86~!|gBG!|g9JO2S7!$'J'!|j2!$HR$71!|g$S72!wk$73!|jB71!#`W=p!|TG>!|T/7!#`G-!xb;!#g&%X!#pv%6nQ!$C4'6sO3S75O3S76Q6hg01aXS77Q1<Q7!$#W3!~F$!#Lb-6hQ54!sv$]!sp$Q3tQ!#5G-O6!#qy-!{#&!tt9!~JF!#}S7!#nG4!s%45WO1S78O1S79!~i-7:!s3/;O!#3127<!s95=!#3D%7=!~=$7>!#3D/!#}`'1MQ!sd$!#3D+!#~F-!t:$!#3D/7:O1S7?!#3G%7?!t'%@O4S7A!#3B;!yu8!|=262Q!${]'O2S7BO2!z=-!#3_$!$8,9!#3T/7!#}sF7>O2S7!#}s26xO2Q7!#}s37>!#3T@7!$7;'7!#}s/!s^$7E!#3T>!}:D3p!}:=6}!}:+7!~/$F!vB+!u{;!|m3j!|m,7@O3O3S7GQ7BQ!|e&G!|e4jO!wm0Q7B!|e$j!x{$@!|e&!sI/!|e$!$Rn%b6Q6hQ3\Q3]!yg,4<O1S7H!yg'H!yg%IO2S7JO2S7K!vX$=!$4v,g01c=S7LQ1JQ6{!#9V0!s%~!s%gX!}^3!s$~!s$&S7MO2!vv%2S7N!$Vp'!$7g$1JQ6gQ1sO2!#Ii%!}I+7Lf0!s]&Q!s]+VQ!$^u$!sI'!sf&!t10OO2!yD'hO2S7Pg01c[Q6g!$8#$!t10Q7P!t2+O!$7V%!sE1g01dk!s4$J!#9C%!sO/7K!s5&51g01eQS7Q!yy$!{;+IO3S7RO3S7Sg01f=!sD$]!s>$!t[+7SQ7OQ1<!$7i5!}VE!#4s14!{a,S7TO2S7U!#4v/7FO4S7V!}]@!$8'H!s2+!s%74=!xm,W!y$5!zE4S7Y!#8}&Y!}7%ZQ59Q7Q!$8:07O1S7[O1S7\!#8r,X!#95/1MQ5VO1S7]!sI-W!sI&7IO4S7^!$8<5!#A-BQ7N!#A/270Q!#@Y$Q1fQ!vr+!#EK5!s%-!$'{$S7_O1S7`O1S7a!u|+2S7!$'KF7ZO2S7!$'K27CO2Q7!$'K37Z!#92A^!#92'!$'K/!s^$7d!#E`nL!#E`/7e!}d%f!#E]87g!wU=p!#EV6KO2S7h!sL'!$#06LO2S7i!#D>$PO4S7jO!$8'P1KQ7i!|n/kO2S7l!|n+S7!#Ki67f!$8'$7n!#F'A?!#F',!su%o!}]'b!#<<D7QQ6|Q7RO3Q7N!$7v$!#;<%gFS7pg01hMS7qQ!~n$!#:p5i2S7rg01iOS7sQ1EQ7kO2!u]%t!$Hb'7u!$Hb0EO2S7v!su+Q7pf0Q!v0$!s[,!sX07rQ7s!#7D%7vO2S7w!s4'UO2S7x!tB'yQ!t:&1Q1E!#8i3rQ7s!$$s'7l!vW$1!tD/V!sb&7T!sb8!$s;%!t9%z!s]/!#9U/!sQ&Q7T!sR'{O2Q7xQ5tQ7Tg01ilS7|!t3$!#mH&K!#mH3KO!#mH%7!#~l<K!#mH$K!#mHKKfK!#mH%K!#mH2<O4S7~Q7!#~o07iO1S80Q2XfN!#~e37iO!#~e&N!#mP18!#~eC80Q22!t-$!#mPI7i!|U$5!wf$i!#mP&N!#mP'NO!#mPDN!tz'!#mP'!$=H$<O<fGO4S82Q81Q27fO!#mP-O!x3$83!#mP5OO2S84O2S85!#mP/8!%:''!vJ&!sK%6Q8!%:7-84!#l8-86!#l8+87!#mP/PO2S88O2S89Q!#mS'QO2S8:!#mS/Q!tD1!sI%;fQ!#mS,Q!tA0;!tA-<!s[&RO2S8!sE$!$~`<!%='22OQ2PQ2Q!%Iw$!%I,+2YO1S8>O2S8?!sB'ZQ2TO3S8@O3Q2]O2!#k+&O3S8A!#k1'!#jj[!$~t94O6S8B!s[<{!s@<!s=:!%C]G!$$I-2~O7O7O7S8C!%E<Z!%%vE!%Dv'8D!sVBsQ2p!%&N,8EO7S8F!ti,!tR[g01k2S8G!s7$q!v&'sO3S8H!$'e%!#M}+3S8I!$+TG8I!vn2O8!#p-H!s+$?!s+$@!s+$Ai2_4__p4!s4$_!{361Cf2Q1Cf3!|A$Cf4Q1Ff0!$+{&5!#<^$S8J!}|&1Ef!s6$K!%Dw$1O2S8LO2S8M!sG+Q1KQ1?!%E<$S8N!#>K,8O!#8C$8O!t-&!%EQ?!%EK/!s+$_f0Q1wQ1uQ1tQ1kfXQ1AfOfRO8!#l3p!uk$6Q7wQ5tQ1EQ7|!s+$~Q7}Q!#64/!#5}'85Q87Q!#4_$8:Q8<Q!#3[?!$3Z{!%P_,!$4/F!$34J!xE%EO2Q2C!$3%u2!$aZ&1<Q7yQ7{O3eQ7pQ7vQ7UO2g01kU!s3'O6Q7qg01l_O6!#P`$mdS8PQ!#C=$3S8Qg01n!s6'!s~,8QQ7{!#PO8!s+%!#Gt>!#RO01JQ7e!#SV/8R!#Lf3hQ!#Gb$S8SQ1fQ!#E~A!#P]<]!#PT3!s>155O1S8T!#P;38U!s95V!#PN%8V!#4<$Wg01oYQ8P!$U]5!sf$!#P@,E!sA-T!sA&5=O4S8X!#P8/!ue%!vq&!#Ib,!#IQ77t!$Ie/S8Y!#at9!#Oh+S8ZO2S8[!#OkE8WO2S8\!#Ok2bO2Q8\!#Ok28W!#Ok@!u]$O4O2S8]!#Ok-!s^$8]!#OknM!#Ok/8^!yy%_!#x0U!zr08^!zr1`!#nc8L!#xL;S!#O~'!ws%a!#YnQS!#8Y-b!ss%!#O{$8c!#O{58_!#O{$8d!yP1p!$P/2!x{;!#Oa-!#3$%lO3Q7t!$`Y0!z3&!sl9Q!$`YM!#Wi,7[!}43!s$3S8e!}D'e!}D%fQ5RQ!$_y'!#Z\'7\!}=8E!s<'5U!#m?%!s/$!sq%gO4S8h!}N&!uV&!$Yg%[Q1;Q8RQ7vO3S8i!|z4!}$+_!t|1jO2S8k!sU7]Q7`O1S8l!sS,mO2S8n!$^|18o!}jGfO2S8p!}j28[O2Q8p!}j4f!}jBh!}j+q!}j0fO1Q8q!}j$!$^w6!{@/!zY/!zH3!#S95Q!{?$1!#WK/!$^PP!wg+q!$^B'8[!$^[+8g!$^[,8[!$^[68oQ5gQ8iQ8ZQ8jQ8m!$^V%8g!#Oq%!x;%r!s4'm!$^Y%8iQ31Q!$^O18`!yA$!$^O<!#3c$!#4k'O!#4k-!#3w-!sm,!$^fdP!#5x0s!#5#$t!#5xcs!#5x0u!#5x8O!#5x:88!#5x/!#5uP88!#5u-v!#5u,!#5r6t!#}q@!zM,v!zM:Q!$_=&8kQ!}a3!$_=<`3KalpB112`f!x{FN!x{@S8w!$OG$26!#Tw&EQ7wO3S8xdS8yQ8x!#]9&w!sD$!$OG%!$__&!t@7Q!t@4S8z!tC$S8{!xD%|f0O2S8}!$]/-1!#^+$6!t23!xq$1EO2S8~!$^2-8|!t_/f0!sJ%90!$^'08{Q5tQ8{g020EQ!tV$!#^D+Q!#^D,8;!#^=$91!#^=;QO1Q22!s,%!#^=GQfQ!#^=%Q!#^=2BO4Q91!$^'5RO2S92O1S93Q2XfT!#^D392O!#^D&T!#^D194!#^DB93Q22Q9!$LnL92Q9!$Ln&9!$Ln'T!#^D'TO1O!#^DBT!tz'!#^D'T!#^D'MO4Q94Q27fU!#^A-UO!$^'8UO2S95!$^'1!s7$!vA05O2S96Q95!#^;,95!#\x-96Q!$^'7VO2S97O2S98!u@$:Q1EfW!$^-1W!t>1fWO2S99fW!#^5,W!t;09!t;2fXO!$^-:>!|W,\!#6a/9:!}t%!vB%9:!s1+!|p$9;!v['!}@-^O2S9<!sj/=!sT$!#UL0f2Q2MO1S9>!#Ru~y!#Z&%!~f$9?!#S$G9?!#S$S7H!~,%7H!$_36P!#S04i2a!%^=%!s~%a!s+$!$_DR9@!#4g-8{!#4;%A!#4_$6CQ6Df0!#6#2SO!#7A7S9BQ!%{Y$S9C!yX'B!yX$S9D!#4l+T!#l23TO!#l2%9E!#4s;!}>$2!s,%!#4sGTf!%`S$1fT!#4s2EO4Q9E!#4s/95O1S9FQ2XfW!#4i,96!#4a%W!#4a2!%kfC9FQ22!s~$!#4aJ5Q95!#4a&5!#4a&W!#4a'W!#4aEW!tz'!#4a'W!#4a'PO4Q9GQ27fX!#4a-X!#4a9XO2S9H!#4a2H!#4a2!xg$IQ9H!#4a-H!#3L/I!#4a8YO2S9JO2S9KQ!#4a'Z!#4a1Z!#4a1ZO2S9LfZ!#4a,Z!t;0!%kO3[O2S9!%kO:!#4d,_O2S9N!#3{-O!#4g/OO2Q!#4\7a!#5E0P!#5/%Q!#4\0Q!#4U$1!$X>7!#l3-!#f\?!#gT$t!s/'s!$l6&!tM,RO3S9SO3S9TQ2x!sO&!s^+2sO3S9UQ9RO3!$\FG!#gC$S9V!u0&!wR&Kf0Q1Kf!tH0WO2S9X!v6%!$Xm$S9Y!|C/!#e}-S9Zf0fbQ1L!$yL%!#5?;!s+$!#54S!tw+Q1LQ1KfT!tW-2!x&,TO2S9[!u</\!#C/'!sb+U!sF/]O!$5a$!#KOT3mO2S9^!$&o89_!#K3Lf0!#G6-!#K/1S9`!#K2%U!#K2:!#>f$a!#K5[97!#K5,9b!#K5@9^!#Z%$9c!#K8D9!#R_:Q8k!#Jw:!#GX$!#9T+U!#9T3U!#9T'd!#9T;U!#9T$U!#9TKUfU!#9T%U!#9T2FO4Q9d!#9T07O1S9eQ2XfX!#9T-8!#9T%X!#9T2f!#9TCeQ22!s~$!#9TJ7!w~$!#9T$7!#9T&X!#9T'X!#9TEX!tz'!#9T'X!#9T'QO4Q9fQ27fY!#9T-Y!#9T39!%}m29!%}m+9KQ9!%}b-9!%}b/9!%}b9ZO2S9gO2S9hQ!#9?'[!#9?1[!sm,Mf[!#95,[!t10M!#952\O2S9iQ!#95C`O2S9j!#30-k!#95/k!#95:bO!#Q,39l!#92u!#yZ'!#8l$mQ2xQ!#yK+!#8SGnQ!#8S/?f0Q9W!#6M%?!#8A&o!#zU-!#8A0pf0fcQ1A!#8A~!y&%Q!#7N$KQ95!#4Z-q!#8'+!sL$1Kf!&^6,S9rO2S9sQ!#8-X!#\W+LQ1KfW!t#/tO2S9uO2O2S9v!#\Zb9u!#8N=!#8K%VO!%<e?WO2S9wO2S9x!#8UL9^!#k;&9y!#886v!#\G:7z!#7x%S9z!#7{Mg021PS9{Q9rfUQ9a!#8}3sO2S9|!w$%}!wF0!x8%~O2Q1\!vZ1~!#\:/!#9,'V!#9,3V!#9,&:0!#9,;V!#9,$V!#9,KVf!$:b$1fV!#9,2GO4S:1Q:0!#900wO1S:2Q2XfY!#YI4w!}3&l!#6s$!#98,:!%&qC:2Q22!t-$!#98JwQ9w!#98&w!#98&Y!#98'Y!#98EY!tz'!#98'Y!#98'RO4S:4Q:3Q27fZ!#9;-Z!xQ$:5!#9>0gO2S:6!#9A0g!#7p+hQ9g!#9A-g!#86/h!#86'S:!$8R0[O2S:8O2S:!$8R,\O2S:!$8R0\!ss,if\!#9G,\!t70i!t7-;!yq&]O2S:<Q!#9J:!#Ja&:=!#93&P!#93:c!#934:>!#930S:?!#96K!$5}8!${t,!#Y<\!#KI'9RO3S:@!$5f&:A!sdA:@!$6n/O7!$4=HS:B!uf&!$}7$!vg&!&bS%9Wf2O!#\=-!#:C+:C!$}=$df^!$wG/!#:Ekf<g022fS:D!~&'@Q1;Q9}O!&iA$Q!#Z,$9!$|G$S:EO2g023?S:Fp-0Q:Dg0249S:G!se0!#5q1!#;K%tO2S:HO2S:!%BE$!t00:I!t0&Jf0!zl'tQ1AO3S:KQ:Kg024jS:L!tD$KO2S:MO9i2b5lemm!&dS$bg025VS:NQ9|O1Q:DQ:E!v~$s!{j$O2Q!u''Q:GQ:JQ1DQ:!#Us$f0Q!t4$Q:MO9!ss+73S:O!#8&&Q!#5e$!~r0!~c+:6Q:7Q!}Z%::Q:;Q!|`;:=Q!{i'!&X+0!$B&1U!s+$WQ2\O3S:PQ2T!$Ao%S:Q!sS&:Q!$A{+O3!%-,1!%,{$cO4!&BU}!%&X$!&,T%2S:R!#bn'{!&_;D!$?\+g027S!tSU9m!$85M9S!%4,/O7S:S!$?3O>!s+$?!wz01CQ8Kf3O2Q8MQ:D!~5$?f2Q1Kf3!#BN,:TO!%IY/:Tf2O3O2S:U!$>6?!&\a%f0Q1xQ1LfdQ1Af[f^O6!tr$!~hrO2!~9$87!}4'r!}4$!~6'JQ9~Q!'$q'g028QS:VQ11!#ef2V!#8S5W!#ei$:XQ1JQ:W!sn$S:Yg028mS:Z!s9$M!y`+1S:[!||j!$?KI!#k=J:[O2!#KjA!#8&%:[!$>]DS:\!wkT3O4!y\'YQ:X!#J`+J!wK0W!wK6]!w=&^!sV$=Q11!#x=$3S:_!xT,!#JP'!#^k-2S:`!sd&a!sY$!#|$$!#X<&!t^%^!y0':9S:b!so,X!#^'0!yY$!'03%Q1N!tP&cO1S:d!sq'`Q1Kg02:ZS:eQ1Ng02;7S:fQ!tT&O2Q:a!#O7%000g02;TS:g!sE'!#B]%!t~%h!#<^+!uT/Z!uT1i!sT&j!sd%:j!t6&!t/+<;S:kQ!sN&!t/$!u0$2S:l!#Bc&N!t/0[!t/1m!t/&n!#>1$:n!#:1%!t/,bS:oQ!sN&Q:c!v%'f!sy,\!sy1p!}E,!sl+=HS:qQ!sA'!sl+!tg/]!sl1r!sQ&r!sl'Q:fQ!s<'!sa2^!#5'-sO2S:t!sN+:bQ1JQ!#ht%S:u!s}&d!#3F,!#W%$S:vQ1KQ!xG$!t:$v!xB'1J!s3'S:w!xM,Q:g!s>'Q!x=29Q!sU&x!w~&x!w~0Q:k!sI'Q!wn29l!s`&y!wW&y!wW0Q:o!sI'!wR0:>!w;3Q:q!s<+!w60!}D-d!}D6z!sY&z!w>0z!w>0!si-e!si4!w@0!sM'f!sM6!|z'7!#\<$S:{O1S:|!ty'!sa'g!sa/S:}!wk&7M!tg$}!ss$!wk&!s3'!wh0!s;%!}2&!uZ%~!}24!t8$h!t80;!#gf$S;1!sd%;1!t+&!x2,!sI&Q1F!u;&2S;!#LN$!s7%!t&-iO2S;!#<k-;4!t,&5!xW%;5!xW4!sI&Q:{!}'1!sw$j!t{16!tX&!xn0!s<'!sg+!t`/kO2S;7!sj/8!t`&9Q;8!xl/!s?&!sg3l!tP1!$$O$S;;!xj'!'-J%;<!#6U,!%OE$S;=O!#^^'W!x?&1Y!uV$!s\'>O2Q1Z!x:,S;?Q:g!sF,@Q69Q1w!sC'AQ:k!sC,B!x]$Y!#@k%C!s4'Z!w1%1Z!w10S;CQ:o!sc,DQ;=!tk&;>!vp-S;EQ:q!sN,F!sN,1ZQ1W!sN,G!s_$!s=%!{n+LftO2S;H!#4/2!sA$uO2S;IQ!#4--;I!#4-,!s3&S;J!{D1!s>&Q!#9E6fvO2S;K!s_&L!{+&L!#483!sI&Q!#9$6fwO2S;M!sj&N!zi&N!zi5M!#4B4!sg%xO2S;O!#4L6!s<'!#8\3fyO2S;P!sD%;P!zI0P!#47/!sT$zO!#3z'f5Q25Q2KQ!'2|%!#=&%heS;QO1S;RQ!%Ph+!sD&S;Sf=!s\1Y!s\$69eS;TO1S;U!vz+f8!vd$f8!'<Q&;VfE!sc0!#4<%:~eS;WO1S;X!sc,@!sc%@!sK&S;YfMQ!tg%Z!sL,!$-a$fH!tn+[fU!sL&\!sL,P!sL%P!sL+]!#`4'p+01A!#`72!s;%!#`:%;^!#`::!sb'22!s0+!#^4F!sS$!s'$!#]I$!t<&!#`I0qO4Q;^!$:s4p+01BO2S;_O1S;`Q2Xp+01D!#`V3;_O!#`V%!sF&!#>o,3S;a!#`YB;`Q22Q;_!uKKQ;_Q;_!#_j%;_!#`Y%!tJ'3H!tW,O!#`_A!sM$!u--!#`e&!se'!#`h$|O4Q;aQ27p+01E!#`h,!s6&!$,V6!sA%2S;b!#s51!s7$!v\0bO2S;cQ;b!#`},;bQ!#Of,;cQ1!#s@5p+01F!s;%!#`w%p+01G!t?1!s9'!tA-!s9&S;d!s0%!tE+!s5$!tG0d!tG2p+01H!t?&!$rN8!x$'!s%:2OQ2Pg02=nS;e!#Wa3!$rn'!s%-8>O1S;fO1S;gO1S;hO1S;iO1S;jO2S;kO3!sm9;iO2S;l!sE,!s<%gO2S;m!s:1fO2S;n!sg,8?O3!s$'Q!tu,!tl';jO1S;oO2S;p!sB&;k!tS3;mO3S;q!sF'nQ!'?:$!#Yo$!#ZS'\!#ZE,;r!w-$!#Z@'!%aE2!s+/!'?C%4!%a[%9O2O4f2!%ao/7O2f:!%al+!'?[$!sj/!sL$6O2f5!s2&:!sl$3!sF08!sl3O4S;s!#[i~Q11Q16O2S;!%fy'!$wR9<O6O7S;u!$u~C!s=8g02>ZS;v!txV!$AH$MO2S;!'=n0O6!tZ,!$4wD!#gz%!uh$43O2S;xQ2sO3Q9RO3!$4l'g02?>S;yQ11Q;w!sU&5:O2O3!s3'TO2S;z!$5%'O8S;{!v3YQ!v-]!#?p$|!v-2S;}!v1I;z!$7V+!uc&|!x|'_!uc-1]Q16!#FW$~!uh/<0!${uY3O!uTBtQ2pQ;|!$FL+!vxZ}!y2O;xQ9S!xt-!v2344!v2%t!uz01!tjD!wI@~!x'0S<2!suC!yDW;t!y93<3!%$xZ!~v9=O6!xABsQ2pQ!#hL'O7S<4!wcI2!u31S<5!'GE$!s$,!#gFLi2c4__x!%#G$ci2d4__x5!s4$di2e4__x!%l&$ei2f4__x7!s4$fi2g4__x8!s4$gi2h4__x!#nB$hi2i5__x1!#Ai$!'?O$!%$d&!#=5F!#FE'3O2S<6f:O2S<7Q:{Q5x!#Ic%!#M4+Kf6f3O!#V>-!#UX&f;O2f9!#P2,<8Q:c!sj+S<9!sm%f:!#Mp'f;O2S<:f8!#M^,1CQ<6Q1Ff3!#JP&!s_'Q1Kf9!tP$!#]3-Q1KQ<:f5!tG/;!t8,EO3S<!%>K$1f!$U2$!ta-=Q1CfBQ1Ff8!u1$!#A:%f8!#M4,!s+P!#kb6c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$!'dQ$!%'J%f0!wW%p+01!#Wx$fA!#6i$<>fPfWfOf^fVQ1LfA!#D@%Mf]f@fUf\f<fcfdp+0!#Cx&!'Fm$Bi2j!$SA%!%+'$ji2k!s7&7!s7$k!s='l3z2!#mQ$li2m3H!s3&mi2n3z25!s3$ni2o3H!s3&o!#hU9oi2p2H!%|y$pi2q2H!sp%qi2r3H1!s?%ri2s3H1!s@%si2t3H!'H_%ti2u2r!|c%ui2v2q!s2%vi2w3H24!s3$wi2x3H!$Ue%xi2y3H!'51%y!sk'z3H!'J%%zi2{2r!sE%{i2|2q!s2%|!s+$!#jx$Gi2}3H1!v2%}!td'~3H1!uc%~i302r!tp$30i312q!s2%1i323H1!td$32i333H1!td$33i343H1!t9$3!u+%ri353H1!td$35i362!'6Y$36i372q!s2%7i382H9!s2$8i392H!x$$39i3:2H!to$3!#3m$qi3;2H!tn$3;i3<1r!s1$<i3=1q!s1$=i3>2H!tk%>i3?2H!tj%?i3@2H!ti%@!sr$!'T&$TpB012`Q7LQ:!%\o$f0!#sV%Tf2O1O3O;Q9b!s;,!#\v+UO2S<!'HM,S<@!sM,!s+$`!s24`!tC0!#~$$8w!%{v$!$iN:8}!%|s-!$h_18~!%}R-!$hL-90!%}R08{Q!$[V,9A!s^%6dQ6eQ9CQ1IQ9D!%yA[9\O2S<AO2S<B!$;Gc\!#a,$!$;G>S!$;G@TO2S<CO2S<D!$;G'S<E!$LyR<C!$?E,<!#QB$!$Ly;<B!$q0I!so$!$Lv0S<G!$;|&n!%[[Y]!%#S5!s8%5TO1O1S<HO!%#P2<I!s95J!%#c%<JO2O3S<K!%mP/!%Zv-!sd$!%#h+!sA0H!sA&6sO4S<L!&lO6!yiC1KQ9[!'k/%S<MO!&WV<!xG'<GO4S<N!%2H9!%#m,<OO2S<P!%#\E<KO2S<!%J/%!%#\+nO2Q<Q!%#\2<K!%#\@!u~$O4O2S<R!sx&hQ4k!s^%<R!%2HZp!}#c<@!}#ET!$Vm;5O2S<S!|u-T!|uP9q!|eA!sR/<@!sR%!|uH!t#$!|u3U!|u&!xk;O!%p10<AQ75O3S<VQ<M!%o~%<V!z_-!#yy,S<WO2S<X!sP9!$7n$<A!#D~-O2Q<XQ54Q<A!%z7-!s{/O6g02?aQ11!uX+O1Q<W!|+'K!sQ'!s|/S<YQ!$,a$<YQ<Wg02@>Q!$^F+!sQ+3O4O6!%{A0!|L&!v=9!%4aB]!#4:9!%?A3!s_04Q78!#410Z!s3/!%5FD<\!#4a&\!#4a$]Q5Rg02@aQ!%zr4!sv$!%h~/18O!&n;,!tK$!%5W+1M!uY6!%}4-!tP%^!%5}%<^!tP%_O4S<`!#5L%!vr&!&n7%2ASS<a!%%R%<DQ1\O3O1S<bQ1dQ8k!%511<c!#4SF]O2S<d!#4S1<PO2Q<d!#4S3]!#4SA`!#4S'e!#4S/]O1Q<e!%51;!#4P>!#<D1?!#7|%!#7y>!#3K%!}g'!%5:I<b!%4n%<P!%5/+<_!%5/,<P!%5/6<cQ5gQ<bQ<OQ1cQ8j!%5/%<!#kM&1cO2Q8rO9O4!t3$!%4|,!x;,S!x;&!%5%0!sF+9x!sF/!%4ZdXO2S<f!vjE!sx6!#8T61KQ<!&=Z-<g!#8dDW!#8d;HO2S<hO!$hS[H!#BX-i!#8qMg!#8qM!t#$!#8q0!%4r1!}J6!%4r;3A2K1pB113Af!xk5a!~H+j!%4J%!yo%!#V[+=!s6-!$In&\O2S<kO3S<ldS<mQ<!'X+&<k!#I`+<a!%4j29!'%@$<n!%k/$S<o!%4B1!t4%!#Jf,!sj/<!$,g/O1S<p!%4Q-<n!tI2f0!sT1q!%4[09JQ5tQ9JQ7|Q9J!$Z3+Y!$Z33YO!#xw%<r!$Z3;YO1Q22!s,%!$Z3GYf!&w\%fY!#xh2JO4Q<r!$Z00gO1S<sQ2Xf\!$l:-h!}'$lf\!#xM1<t!#xMB<sQ22!s~$!$Z$JgQ9!%B/&9g!$Z$&\!$Z$'\O1O!$Z$B\!tz'!$Z$'\O!#x>&UO4Q<tQ27f]!$Y}-]O!$~h8]O2S<u!#x51!s7$!#x5-<uO2S<vQ<u!#x5,<u!#vl-<v!#x57f^O2S<wO2S<x!u@$:Q1Ef_!$lO1_!t>1f_O2S<yf_!$Z8,_!t;0y!t;2f`O2S<z!t0$!%kWK!%jhO!%h`D!%g?fQ8H!$N_G8H!%fik!s+$!%fa68JQ!%eu-8N!~'%8N!%e\hf!z=$f`!%e\vS<{!#5R19J!#4t0!&yV$g02B1S<}!sQ1g!#;n-~O1S=0!&mh'!%6'$:8!sI-=!#BP$!#h0+31Q<!#ZW$S=2!t%,=1O1S=3!#6=%1!$EY$BLQ<~O1f0O4Q=2!#ZO$f0!|J&\O2S=4!#7v'1O3S=5!$:V+!sA,O3S=6O!'{p,]!#6|,:<!#6u$=7!#6u;]!#6u$]!#6uK]f]!#6u%]!#6u2NO4S=8Q=7!#6x/<wO1S=9Q2Xf`!#6x,<x!#6x%`!#6x1=:!#6xB=9Q22!s~$!#6xI<wQ<!$iz&<!$iz'`!#6x'`!#6xE`!tz'!#6x'`!#6x'YO4S=;Q=:Q27fa!#6{-a!y>%<!#6~5aO2S==O2S=>!#7%/==!#7%1!sK%?Q==!#7%,==!#5l-=?!#5l'S=@!#7+/bO2S=AO2S=BQ!#7+'cO2S=C!#7//c!#7/1!sI$Dfc!#7/,c!tA0D!tA-E!s[&dO2S=FQ1!&fxR!%5`P9T!$#Q0Q9UQ67!%51O!tV&!ug&KQ9!$T',!s6$Y!#HN$3!#55-f0fj!+Sz$=G!#4hp!tW,:r!tW1!#J1$]O2S=H!ta&!%4W+:t!sS/!${E<!%3mL:u!#J6?^O2S=I!#J98!z,%_O2S=JO2S=K!#JC%S=L!#JFT=J!#JF,=M!#JF,S=N!#JIA9O!#JIM!t&$!#JI+S=O!#JL,!+59<!#G'$!#6t+^!#Fr3^O!#Fr%=P!#6{;^!#6{$^!#6{K^f^!#6{%^!#6{2OO4S=QQ=P!#6{/=JO1S=RQ2Xfa!$@O3=J!yz&l!#4c$!#7'-S!#7'CRQ22!t-$!#7'I=J!xD$5Q11!tH$!#7'$a!#7''a!#7'Ea!tz'!#7''a!#7''ZO4S=TQ=SQ27fb!#7'-b!y\%U!#7'/!#5j$V!#6y0A!#55+BQ=A!#6n-A!#5S/B!#5S,W!#6n/cO2S=XO2S=YQ!#6n'dO2S=Z!#6n/d!ss,Ffd!#6d,d!t70F!t7-[!yq&eO2S=\Q!#6d=9VQ9Zf0fk!%BH2!#4Zl:tQ9=!%Al4_!#AU-]O2S=!$du$!#XdbQ1Kf`!t&/_O2S=!s8-O!#XyD!%AZ'!sb$a!#4u>`O2S=bO2S=c!#4u'd!#4uUb!#4u-eO!#X=6!%AYF!sa$!#Ww7!#4QL_!#4Q,<y!#4J%f!#4J;_!#4J$!$KdKf_f!#_;%f_!#4J2!v]$gQ=f!#4J0bO1S=hQ2X!}X$!#4J1b!#4J'b!#4J2i!#4JChQ22!t-$!#4JJb!wq$!#4J$b!#4J&b!#4J'b!#4JEb!tz'!#4J'!#3~%jO<O<f[O4S=kQ=iQ27fc!#4M-c!sM%l!#4M0XO2S=m!#4M0X!~v,YQ=X!#4M-X!#3</!'-4,=n!#4M/dO2S=oO2S=pQ!#4M'eO2S=q!#4M/e!ss,\fe!#4M,e!t70\!t7-r!#4M%fO2S=sQ!#4M>nQ9pf0fl!%>T2!#B%m?Q1AQ!#40$tQ=M!%>A1!#3E$uQ!#4Ija!#47-S=v!#4FO!s+0!#fA6=v!#f1D`!#f1:==!sY%!#f-3!%=e7!s`0v!#B#/!%=\/!#3~BfaQ=_f_Q=c!#4z3uO2S=w!{[%x!u^1`!u^/S=yQ!'?1'1>Q=uO1S=zfb!#312!sw${!}$'!%;IC=zQ={!~wKuQ=u!~w'uO2O<!~F,=j!'?<-`!#6]-z!#6]%|!#6];`!#6]$`!#6]K`f`!#6]%`!#6]2QO4S=}Q=|!#6]0=O1S=~Q2Xfc!#6],=?!#6U%c!#6U1>0!vWD~Q22!s~$!v\K=Q==!v\'=!#6U&c!#6U'c!#6UEc!tz'!#6U'c!#Cy'\O4S>1Q>0Q27fd!#6R-d!yu$>!#c~5Q1Kfd!#?/,>3O2S>4!#d61>!&Pp2>4O2S>5Q>!&Pp->!&Pp/>5!#d67Q1Kfe!t?/6!sH%1!#Ud/fO2S>7!tT37!tT37O2S>8Q>7!tT/7!tT08!tT8fg!tD0fh!#e^1h!t81fhO2S>9fh!#8H,h!t50!%s'3iO!'R3>!&J#6!s%'!%791!$\+-8@!$\$$]O2!sM4m!$\j3n!$^4+[Q2T!$\e$S>:!sf8!$^C%!u_$;Q>:!t5;n!s/&8?!sy&!&S]1!$]s&!$]L6bQ11f4O2f2!$\:+!$\~75!$\~$!sJ+3!$\j-!$\eCj!$PLO~!$RmGq!s2$tQ:RO3S><!$U]+!#iXV><!%991!$Qx88O6!$VhG!ufQ!t:99!$S4Ct!u~0!#\X$:R!%jc$3S>=!v1b=!v11<5!uqG8D!$X9e9S!tC'!$V~o:!vpC:RQ2pQ!$cf'!tN/!wOF!%J&'!$VrU!s+$c!s+$d!s+$!#onH!#4P+<Q1Cf5!#5R$f4Q1?f3f2O2S>>!#7/->Q1EO2!'tR$!sZ&8!sZ&1Q1?f4Q:TO2S>?!s[/?!#6U,f1!#6T+<!&4R%f7Q1Kf4!#=B-Q1Cf<Q1Ff6!'mh&!sO$5f6!$T`E!$TNB!#qv9DQ1Ef!#]x&!#:y,o!#Fi1!u&+EO3!sR/foO2O2f7!s1$Q1lfqO1f9f8f:f<f=fiO>!#I~,P!#Ix3ai3B3z!$Q}$3!sK%z!s+$!'Q;P!#A]$!#>r/!#>c1=oO2S>@!#N70o!#;>'=pQ=o!#N7-o!#L~/p!#L~+>A!#<n/!&vX$>!#kK,fO2S>!#kK0f!sp,sff!#<j,f!t40s!t4-D!#<m%gO2S>EQ!#<p+>Q;!$\-$!#AL%;3!s1+1NO2S>F!s4'JQ;7!$\X%!yB/!%WG2;!&1I/;:!%WD:!';k/S>G!$mI$>H!t+2!%6M-m!sY1I!%2E%!%6:&>GQ!%5{-!sy&O2Q>HO!%,U/!s@&Q!%5h:o!t61J!ti&K!{=%>K!s~&!sw'kQ!sI&Q!%5]:p!sw1L!sw&!vE&>!%6C$!%,o-!sI&!%5Z8q!st1N!st&OQ1!%-#/!s?&!%5]8r!sj1!%\C%>QQ>!%-7+5yg02BmS>RQ!sG+SeQ>S!%2:+sO2S>T!%/7%!%2:&;HQ!%20/!%+B&!yY$!s3'!wV/!%2|'!%2,,;J!w4%;J!z20Q:k!%2\+!%1p,!%2G$DQ;L!vj4!%2G'!%1[,!%1o&!vP1!%2,31J!%1e';O!v6-Q>R!s?'S>UeQ>UQ;<Q;?Q;@Q;AQ;BQ;CQ;DQ;EQ;FQ;G!sY&!%6B&>VeQ>Vf4Q;TO1Q1wf;Q;QO1!zK4Lp!%,g$S>!%Nb%>X!zA&X!v3&S>YfBQ;W!sc6!sf'BO2S>!%H-,!x7&[!sp&[!{3&f3Q2GQ2FfH!%qb$i3C1apB013CQ2FQ2IpB113CfIQ2MO1!%ah^!$vCWuQ2xQ9!$nR&S>\!$yC-!t69!%bxD!%b=Fp!%b=0!'`^P!s/$3!$&d->]!$mB+6a!w{-Kf!}G0^!we&^!+kL$!#5i-!#yb0!$iN%GfY!yC%!$dg$!#;f/i3D2zhpB213!$i[$pp!$dB'33!tR/p+01@!tU/_!tU&_!,YZ%e!sf$!$fm%!s+$~!sl$!$dH$!$dZ$!$f9%!s2$!$eB$!$ef%!tD,2!$eD$;!s+$>!s+$?p!$e25!%YA8i3!,3X&!$f#$!sC%!%e<NFQ!%Xz':v!%X[$>`Q:wQ:ZQ:vQ:[!#>@?>@Q>AQ!#=:$>CQ>DQ!#<@$!%V>`wQ>`!#b]':x!yV$IQ:_O1!%Dw,!~v&Q1Kfc!#B0-S>a!#3$%b!#>3$1!y6$!%Ui'!sg':x!sE&Q!%Ui-b!sq/!#7s1>a!#7s/!t6&O2Q>b!#<C1a!#7k4!t~+!#Y5$c!tr&d!yl&d!#8%3!sI&!%Bs7Q>6O2S>e!sk&f!#<'%f!#<'4e!#8?4!ub+f!vU1g!#8V6!s<'!%T_7g!sg1h!sQ%>h!sg,fQ!s<'!sa2h!w-5!%GO$;5!w<21J!%L4&S>i!wG1i!wG'1J!s3,!wO0i!wO8;9!vW&!%YK%>j!wD4!sI&!wD3;;!s`&k!w9&k!#<R4;!w96JQ!#C%%S>l!w,8l!w,5>!#>I%>H!vn0H!vn/>K!vZ/!#Aa'!#D5'NQ!#D5'>O!vG&!#AB$!vG2N!#D54>Q!v<&Q!#Ck4P!#Ck:>!&>?,S>m!uj&!%\J%>n!z_5m!#Cd7;H!sm/o!sJ%!vQ2o!#CZ7;!'kV,S>p!sJ%>p!va0!s<&!sZ,K!#>R1Q11!#@TA!%OE7~O!#392!#?a'@O2S>q!z}1q!z}/q!z}7q!z}+>Y!wD-W!zZ8>Z!zZ&r!w4&r!w45Z!zZ6!tq'CO2S>s!z\8s!z\5!s]+DO2S>!%_T%>t!w-0t!zi/!sW+EO!~O,;RQ;SQ;UQ;VQ;XQ;YQ;ZQ;[Q;\Q!%L>1!'?83!s;%!$2Q%>u!%L>>!'?>$!s0+!%L>JK!s'$!#je$!t<&!#m]0{O4Q>u!%L>8LO2S>vO1S>w!%JR%!'?W4>vO!%L>,!'?Z2>x!#muB>wQ22Q>v!uKKQ>vQ>v!#m-%>vO!%L>+N!%L>-!'?`E!sM$!u--!#n%&!se'2O<O<p+01GO4Q>x!%LA%!'?l-!s6&!%LA:OO2S>y!#lL2!'n6%!v_,yO2S>zQ>y!#[f-y!#UQ->zQ!#lL6p+01PO!#lO-p+01Q!%LA4!'?i1!s9&S>{!s0%!tE+!s5$!tG0{!tG2p+01RO!%LAbQ!%L<4;pO!%Ka3>;O3S>|!#lh2;n!#lT'!%K88o!wY%!sS%!%K2&;l!s/&>|Q:P!se,!%Jf:!%I-D!%GrD!%E/E!$UO[;~!$UOG;~!%BoQ!%DID!%AoD!#Oy9<2!#OLD!#P\WqQ!#h6%s!$IV$!#Pg'!t>E!%B,D!%@|,!uN;5O6!%@h2!#hv_!+R~$f!s+$g!s+$!,8,$!%@1T<7Q<8!#AE'f7O2Q1Ff!#a-&!%>`'f;!#=l'f<!%?t0Q<;Q<<!%>9+>}!#3Q&?f8!sw%!#Rl&!#Ri+>}Q1CfCQ1Ff9f:!t9%!+G8%!s+V!%>ZsWO2Q!%>P:W!%>P%=f\fcfdfip+01O!#6#$!#QP$!#T;$j!s+$k!s2-l!s+$m!s+$n!s+$!%=x;!s+$!#Ru$!+X%$!,^b$!#T1$!,f6$u!s+$v!s+$w!s+$x!s+$y!sJ-!#j&${!s+$!%<{/!s+$!#U,4!#jf$!%<g$!#U9@6!s+$!%;s$!#UE@<!s+$=!s+$!#UQ=!%;]&9Q!%;]2<O1O9Q=e!%;[,9O!%;h09<Q1q!s[/!t0$A!s23!s+/!tB%3AQ!$_5%j!%:?$!$pC;o!%;\1!{:%!$oy-p!%;a-!$o\/q!%;a09JQ!$b,-!&=2$Q!$ak'=!%<8$!s4'1!$`n,!sY'!&~B$S>~!sK'3!$ah,g02D8!$a;+>~!&q1$Q=5Q=6Q!$_0$!$\E/!$\6'=>Q=@Q!$Zp$=CQ=EQ!$Yl@9VQ9ZQ!$W\y:rQ1KQ=!#M:,!#X|+t!v{$!$<P]9N!%89&?0!$IWF=IQ!$Vn2!$V/-!$H;$!$U;/!&bCC!$S\$!$Pi/!$PZ'=VQ=WQ!$OQ$=ZQ=[Q!$NWA!$A0%k!$A0~Q1AQ:s!#IC$<w!&Z7-!w]&=!w]ej!%$-_=y!$@S2=aQ!$Mw2!$@-D`!tN%!$@-6!xDD9{Q=]f^Q=K!$@/3tO2S?1O1O2S?2Q?0!&VL2=!'FV/Q!$LH$!$IR/!$IC'=mQ=nQ!$H:$=qQ=rQ!$G@@:BQ!&KQ&lffO3!y8qfEQ!&KF1?2O!&J</?!$o8$S?3O!&I<0!s[/=x!s[1=!%Ko$S?4!&Jq'=_!&Jq$?5Q?5Q!&Jl$?5O2S?6!&In&Q:NQ?1!&J^$?3Q1D!zU$!&J^4?4!sB$!$yi$f0Q!sy%!sn/O!w|'!wQo!#Bp+!#pWT!$wgC!#FW,!#JvY8BQ8E!sd-!&H4Q!&H--!ww$9!$+6+3!'`+$8LO2Q!&G`A?!$,0'lO2flQ1Af?ffO5!zuq!|t]>!#fo+!#a{$hO2Q!$%o-!#g$'i!#g$3!$&'2!$@f>!y@\>\!xn]!--J0j!zHU:@!$6W/Q2{!%#4Y!uz/>]!yU%6`!#Wd%!#V}$^f3O3f5O!$~zG!#3M'!wh/m!#kj5EO!-%[&mO2Q1Afmf@fg!&Nv/!z>;!&NvT;Q=M!#FY-=!#FDVn0112O01!%?G$f0!+_O$3Ai3F2b!#IL$FOBO!u2%!%[nA!sr9!sJ%!sl%i3G3sf!um$3G!s{%3G!s?%H3HN!tJ%!u\%!+[K;!t4:Y!tz1!t,,i3I2RD!s2$Ii3J1!t,$3Ji3K2Hn!u{$K!t#$O!+Yy$!+Yw'1012!,eD%!t/$[!s+$J!sR$!sX%L!s+$M!s+$!-+iAi3L2IH!t<$!s\%5f0O!%n1$5o").
Qed.

  (** From the entry (a1 not yet reduced to the byte). *)
  Lemma memchr_body :
    evt psegs POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_memchr) fc None m (seg_rom psegs)).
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
        F (Z_to_bv 64 AddrU.f_memchr) fc None m (seg_rom psegs)).
Proof. intros until buf. intros BUF OK MI. apply memchr_body; assumption. Qed.
