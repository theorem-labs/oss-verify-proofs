(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]







































 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrP.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_F_memchr () := KReplay.lz_vm "#$V<I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!tm>Z01C!uV@;bv_unsignedC;9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DP8F_memchr!s_&3NOB!svo7A_bound!u~<3ad!sC=6of_natC!v~19Datatypes6length!t'=pow!w+@2!wf>t!te=moduloC9!vFU3Lib8StepFast;sf_evt_stepC:!w;]5DPImg5psegs!sn_!x'+;!s,%_post!u\[5Frame3mkR!{0A7Z_to_bv!x3=sub!}=G1K!y=<option02!wx\PropExec7seg_romK!#4'C!}vBD!ul&_obligation_1K4ELinuxProcessSemantics5Riscv5Instr5instr08!sRHaluop01!um[6MState2MS!t<A7Prelude4tree02!sSO!w{E!sH3!#6\$2eq01I!sbC0I!sb;0C!ts:?!s<2>!u'$!sE+:fetch_word!tL<4bool!#9t-!sF82!tPZ8is_ecall!tN=prod00I!ydM!tz>!sr$1C!xAADecodeC:d!s-$_any!#5rc8sf_congTK!vEY>machine_result01I!snY=!sn'state!yN=!v$%3Sem5alu64C!{kIsex!#:}2!zc%8eq_trans!#4bc8alu_addi!sp[4StepD!#?T&_!#4h&add!u087f_equal!#7w;7add_0_r!#5EM5!sRG;branch_con!zqE!wG&6bv_eqb!zml1!y6E2w0!#8j@6!v{&!tbc<sf_!v1&pc!xk\Exec3evt!#4}A1!{+<ind_r!#=t<eqb!sa86!sa%!u-[7ZBridgeBinr64!#GR'_lit!syc6zr!sm$!uI24Znat5Nat2Z9is_nonnegC4!sK&9micromega9SatDivModCZ_mod!sP&!sW'!vG;>pow_po!t#'!#:x74True!#K;=:pow!sf9!x=,:comparison!sp>7!sL%e!y+=list02I!uv5:ZM!s1';!s|%!wJ$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!#@e<!sF%!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKin!#B==uni!t\?4kind!wX8!t|35!sJF3!sJF4K!ulL!te77EnvRing5PExpr!{BF3Op2!u38!sp27!sIE!zK>!w,$1!t[I3!t8E4!x^<8B!v<&!sH6!|S-CZ!sT$Checker_sound!sXA=!sX0!sR6!{C&4fi!#WH=6eqb_eq!#Bfc6v!#Bd$!#>:?9bv_!#Zt%!#Ns`6w0_lit!#?PEnd!sKEnot!#@gF!#Pxb6ret!#@:]!sl&;!sl%_fold!#Fr_@!#Fi&lit_self!wZd1!#?f^!y`+9b_addsext!#GiM4!tEW6Common6StrFun:!#[]%res!#C9+7Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=impl!#ORJ<MemImageType7Segment00!tp?@r!uS,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;'!#MyF5bvmapI!#RnHtree!wG7!u+3<eq!u[O8symmetry!t$IS!sT%ic!#j%n8res_none!#<AH1!#Np_8evt_d!t;$!#=v/!#^@&x!#E=3!s@,0!tH[!#fq$5munch!sja3ivl!tTbwmon!#ki[3Mem7mem_inv!sj_8bytes_at!wM83a!#WO$!sA7no!#n><7eqb_neq!z\o!#la&tai!#ZX<6to!#qF$!{#4;Zify!|P&;rew_iff_rev!#I<;3nat!#Pn=3max!t5B5mkrel!v\87iff_sym!#TQ=7inj_iff!t3Eapp!sK68ZifyInst@!#tR$_!v9%_eq!uJ<8max_spec!}09or!#Sv>div_mo!#vF=mu!w~=3di!#pn<=mod_pos!#wOA!sM$neg!sM25!v+%PreOmega1Z;div_0_r_ext!sL>mod!sL'!|&8!#Wq$!#5[[9LiaTuning9zify!#5a%!x44!#O027!wa85Fals!#:5/!{327nat_i!#KU7!yc/7!|#&!#8OC!#W:%4!#Ml=3Pol!#N|-!#z{5!#QqF6!#;$qadable!u~+5Lists4List9nth_error!#6O[Arr<!sl+_l!#jW3Peano2lt!t/_9u8ro_read!#8F^2wa!#4&=6inj_l!#aw>8inj_succ!#s'Y=ov!u:$_bytes!#nJIzex!#P>A:bv_extract!z8>N!#kC<!u,36BvBase@le!tx%_to_wor!wB`3zxb!sf_Azext!u]'!te$!#No[!#kP-load_goal!#NrM6!sRHmsiz!#6%]!tt+?sf_install!t|$I!#UHC4core00K!sOJ!#qJI9bvmap_set!uId7sf_refl!#7`;3fs!$2}<3s!#n>d5zr_bv!#_L;!#k4-2!sLH3!#A$79False_!#]^/N!#=W'Nat1N2le!uCc:zr_mod_any!#9-n5NOB_S!x[\!#_G-ndi!#@P;4lan!#_=bA!#sO-_wrap!$4LAbv!sL$!$0}M:!v#d!#~0$n!#~0\!vq/sltu!#E/<b2z!sC=ltb!#g>D3!zSd!tr%_b2z!w+N5!w+isltu!#7wM:!ucc;zr_lan!#zf$!}9n!#`i&mi!$'[83iff!#[a>Mtrans_co_eq_inv_impl!#a%=!#\t4ff_Tran!$<{$!uQoAb2z_word_zero_iff!zp<6ltb_g!#JGF9K!#O&:2!v^86eq_sym!xmc<zb!xm%maskK!#oc?!#yj/!#qVE5!v4<9add_assoc!$0TS2!#<J;4neg!$+#85proj1!#Ja'4Bool!s'$=negb_true!#Tg/!sG,>!sG$f!#;P$ff!w3c7zr!#Ec_!#>A'inr64!sl[4Exec6evt!#t2]!#:[%C!#o6&!$Oc-!#Vp;sub_0_r!tBb=!tB'plus0!#>ts0!#^Bvhead".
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
    ltac2:(KReplay.run1z (kr_t_F_memchr ()) [] "#&,;p%1p%2p%3p%4p%5p%6p'2g0000S10g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16!s2%7O1S18O1S19O1S1:Q!s%1g002YS1;g0034S1<g003PS1=f6O2Q1<f6g003nS1>Q19p,2a2O2S1?O2O2g004XS1@f7O1g005hQ1;Q1<Q1=Q!sT+0O2S1AO2S1B!sD%g007<S1CQ1Ag007YS1Dg0089Q11Q12Q!u''Ep,3bufO2S1FO1S1G!t=$8Yg0096S1H!uk$!uc&IQ1HQ!uX%JO2S1KO2S1L!t=$!t^+?O2S1Mg009TS1NQ1?Q1KO2O2!sI+g00:0!u-,1O2S1OQ!t7&3!t,$O1S1PO1S1QO2S1RO2S1SQ1NQ1RQ1QO!v6$TO2!v8&:PS1Ug00;]S1Vg00<eS1Wp,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fc!w3$!u0$!wk$!v]%p,1mOGS1Xg00>6S1Y!tO7f8p,2t1p,2t2!t[,g00?8S1ZQ19Q!wt$f9!uY%[Q!s;&!uw$\!s4%g00?^S1]Q1?f9O2S1^O2S1_f7f6f5f4f3!uRY2t3p,2t4p,2t5p,2t6OOp,1F!tQ'HQ!{n4!{t+@;S1`Q1`!s7$`!sF1`!yR+aO1S1bO1S1cO1S1dO1!s$,S1eO1S1fO1S1gO1S1h!sB+2S1i!w=$g00@`S1jQ1:O1S1kp,1mg00ABS1lQ1V!|#$BKS1m!{C$!}A$n!u-$`!tc-!s/2!sA/dO1S1o!tb/p!tq/!s9%qg00BnS1rQ1nQ1qO2O3S1sg00CaS1tg00DMS1uQ!tS&!t&%!uv&vO1S1w!t`'!v+$xO1Q1rQ!s<&pO1O2O3!sc$!s8%!vL$y!sI'y!t<%z!t+'!sD${!}&$rQ!s/$!sG%|O4S1}!sg$5O1S1~g00E9S20g00F;S21Q1:Q!s+@g00Fh!w-%22g00GUS23Q1:!y-%2Q22O4S24Q!s;$f5O2S25!s;$Q!sM+2O2S26!s{'2!s?+s7!sf+7!sV-gpO2S28!tY1!s\-3!s\&!s8%Q1\O2!sL43s11!sM&O4S29!t,-raO2S2!uf8!se&f!t01!}O$O2S2;!t[69!u9+<!sV'f8O2S2=!u6<5!sY+>!u9'_O2S2?!sR5t4!sR+@O4O4O4Q1k!wv=!u6'!s\,A!tE,0O2S2B!t^68!sT+C!w|/!wL$D!u<<!t2,EQ!u18!vc'S2F!u/$!s`+!t#$G!u6>p,2s2!sd+H!vC'[!xV90!sP+I!u5/!wx$J!t-<!zy,K!vS&6O2S2L!u?6!wv,M!wJ%O4S2N!#5g7`Q!#4\+S2OO2S2Pp,2fcQ!#4R$Q!#4M%O7g00H7S2Qg00HQS2RQ11Q1nO1S2SO1S2TQ23Q2SQ1sO2S2UO2g00I3S2VQ2Tg00IMS2WQ1VQ1iO2Q2UO3dQ!sr$JOS2Xg00JoS2YO2S2ZQ2VQ!s9$KOS2[Q1sO1Q2Y!sW%Q2Rg00LOg00LoS2\Q1!y;$]O1S2^!tP$]g00M[S2_Q!sD$Q1}Q1~O4O2S2`O2!t&$^g00N;S2a!t&&`O3dg00NlS2bQ!#@z&P6S2cg00Q>S2dQ20!{&=!s+%4Q2L!}9&6Q!~|%8Q29O4S2eQ!}s3AQ2;Q2<O4S2f!x;&9O2S2g!sG'!|v&f!uT$hQ!|ZK!#4v&BQ!|$%!{s+E!zQ'!xm%]Q1?f:O2O2S2iO2S2jQ!{Z'!{M2H!s_1CQ1A!s_%O2Q!z}%!zp+!zU'7O2S2kQ!z:'S2lO4!z:$!yp;O2i201tpB0120g00RES2mQ1uQ1_g00RmS2nQ1{!tN$|O3S2oO3S2p!sD%SXS2q!tM$p!tr-^Q1=O2S2rO2S2sQ1_Q!sK6>!s/$_O2!#9r$2Q2sg00T6S2tQ1_!t@$|O3g00U@S2u!s{'O6g00VR!yq$!v5&O1S2vQ2rQ1^g00VoS2wQ1^O1O6O6O5Q1U!{^$XQ!}9&!u}9Q1mQ!#>153!s5:o!#=t2!#=~,2xQ!#=y$2xO2O3S2yg00WPg00X<Q!#<p%w!#<h&w!#<h&2!#=1'xO1S2{!tY$cO1S2|Q1rQ2{Q2|!sO%}O4S2~Q1~!{}$!uK&X!|E%XnS30!vw%!w1'=O2S31O3S32!#4,6!s%%f!u8033O2S34!#CE6`Q1g!sP/5O2S36n010!s#$20000S37!z$9Q2QQ!#4X'2yO2S38!~s&TQ!#4N$2PO2Q38O3dQ!#49&Q2[Q2y!#44/!#3r%Q!#3m'!v-$O4O2S39!#3m&Q2a!s^%39!#3h$Y[!zC$cQ!#3X5!#3'-fQ!~h0j!~^1!|]&f0!|\=11y!|\$1!w^%Q!wY'g00ZeS3:!{=$[JS3;Q19Q2PQ2nQ2!|p$2}O3O3Q!s?+!wH&~O2O3!w'-101Q37g00[oQ32Q2OQ33Q35!y&${Q2}Q2QQ10Q33O2!s1'5O2O9O4!sU$X!vc$Xf0!vI&X!tp&2iQ31O3f0O3!sK$!sA-!#4h-<!}e$!sP'g00]=S3<!|t'!#7QFg!#7Q7Q!#BC;k!sV&!#7\$!#5?%<O2S3=!wo-!#6a3=O2O2S3>O2S3?!#7lK=!#7l<3?!#7ON=!#7O@:O2!#7L'!#7I&XQ1:f1Q34Q!|c3!z+:3i221KpB1122f1!wy<;!wy+S3@g00^>S3AO3!y3&1=!xw%!s1$!#7@%31O2S3BO3S3CdS3DQ3Cg00^^S3E!yf$B!},$!#>i%_<S3F!#7y&!tE-!w@$G!wL%Hf0O2S3IQ3AO3i231z!|2$3f1Q1=f0O6!u3'!so'3>!#8j%S3J!s[$g00_YS3K!tN$H!tN+Q3Ff!u:%S3L!sO$!t#&0Q3Gg00`5!s-%aH!s-%bOQ1FO1S3M!#Vt&GO2S3Ng00c4Q1OQ1QO2S3O!sD'OO2!s1'QO2Q1SpB1000!s+%S3Pg00ceQ1IQ1JO2S3QQ1N!sS$IO2S3R!sa'JO2!s?'KO2!sc'!sr&S3T!sN'!s\$Ug00dMS3Vg00di!t&%f1!uO$000i242Ha!u[$4S3WQ3UQ3V!sf'KO2S3X!tq+!sI$Yf1!#Ct$eMS3Zg00f3S3[!t='O2Q3ReS3\O1S3]Q3Sp-0!s%+!y&$0g00fTg00g4S3^g00g`g00hLS3_!sC%i5S3`!s1&^S3aQ!s%$g00j=S3b!#8x$cO1O2Q!sX$Q!sS$Q3cO2!s1'bO2O3!xQ$j\O2g00kHS3dQ3^O1!s<$khS3e!s5$g00lH!t:%lfS3fQ10f2O2f1g00mDQ10O1O4S3gg00mbS3h!s8$g00n@S3ig00ndS3j!s;'oOS3kg00onS3lQ3lg010NS3mg010nS3nQ!sQ&Q3kQ!sG$Q!sB$1RS3o!sB7f4O6S3pQ!s`9Q!s[:5O6!sX<!soP6O6g0126S3q!u0:2ZS3r!v\$13ES3s!xN$4O2S3tg013hS3ug014O!sI%52S3v!sI$IO2Q19O3S3wO4g015US3xO7O7!tY;7O6O7!sG$1jQ3lO1Q3i!uXP!u88Q!u3$Q!tc&!~Q$yg0165S3zQ!uD&!#Y+%2S3{O4Q3xO7!ssB{Q3zQ3t!sS&!u$/!tiWyQ3zg016\S3|!s7$tQ3{O3S3}!t\I}Q3uQ3w!t\+O8O8g017?!s[,mO2S3~g017af0f2!#=d$Q3A!#=e&g018Sf!{}$Q3AO3dg019?!vQ%f1O3O4S40i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x2!s4$9i2:4__p!sB%:i2;4__p!sB%;i2<4__p!#7:$<i2=4__p4!s4$=!#3o4Q1;f2Q1;f3!#g>$f4Q1Nf0!#g+%f5!#<@%!#g4&f2O2S41Q1<f2f1!sA0Q1]f2f3O2S4!s=$NQ42!sm&!#7f-pB1128!s+$9!s+$:!s+$;!s+$<!s+$=f0Q1TQ1MQ1LQ1BfDQ1?f;f=O8i2>7__arith!vC$>i2?7__sat19!s7$?i2@!s7&8!s7$@!s='A!s=%20!s7$Ai2B4cstr!s4$BO!uM$3!#;Y-3G!{U%44!x@$!vL+!#;I+1f0O2S45!sF%2VQ10!v3$3S46!#9\%47!s>&1f0O3S48!sd,!v]$S49!sd$S4:!sX%Q4:!sX&3f2O3S4;!s>%g019^!t@%f1n20!#@8&12!s-%0i2C1m!xS$Ci2D1n!s1$D!u+&47!vv$C!s+$Df0!#>k%@O2S4<!za&S4=!#?x%!s9$O3S4>Q3EQ1:g01:>S4?Q3:g01;F!#P8%2S4@O2Q1!u#%:f0Q31O3i2E1b!tK$ES4A!sg%Q31!sM+Q4?f0Q!s`$3!#<N$12E!sM&!#CQ+=!sH$O2Q4AQ2Q!si%O!#Md'CQ3B!sG&S4BQ2u!sW+6!t3'B!t+$e!tB+Q31!tC,e!u@&nO6Q!#T#$3:Q2oO3S4CQ2tQ3:!#Rk&!sw,C!u;%eO3!#R>,!#FR:!s+%!#G]&>O2S4D!#HOP3=!#HO6AO2S4E!sL'!#HO6BO2S4F!v8%G!#HO'S4H!#btG=!#_-&4I!#H\74G!#H\%S4J!#H_GB!#H_@?O2S4KQ2MO4S4L!#He,34!#V1M!#V'-vO1S4MO!#Ux24N!#Ux%4NO!|e$OQ1tQ!#li%wQ1HQ4MO1S4P!#Uy%4PO2O3Q2zQ1|O4S4Q!#US&!u6$!vl/!v#>3!~?$R!us$S4SQ2JQ!u[0!#UC5!uG+e!u922S4T!#U9E4OO2S4U!#U9134O2Q4U!#U924O!#U9@!ul$O4O2S4V!#U9-!s^$4V!s^$!#av%!#U:9!s+54Q4K!{pH4I!{b2!{@$W!sJ'!{b7CO2S4XO2S4YO2S4Z!{e-[!{eB!}U&S4\!{^9Z!{^+]!x]7h!{G;@O2S4^!{G&_!xj-!x<;O!#=[$0!#3w$f0O5!#5r%4?p,2raQ4!sy$`!t4$V!#7C$=4S4aQ19f0g01=YS4bQ19g01>>S4cO2S4dO3g01>cS4e!#pl$!#6w9H!#CN&4f!t-+Q!t%$Q4`Q!s}$f0!|#$!so9!#~e+raO2S4gQ!#P@$!sl+!t6$f0O2!ss%Q4fO2S4h!sw63!th%!uj%!tZ1f0Q!sY8!uC'!s>+!s^+f0!sS6!#9M$!s>,2!t+%!w+&h!vQ$?i!sD'6!vB&4gO2g01A4!s?-CQ4g!#U$%wQ4g!s;$!ul4!sM&!#:u&!u72e!w34!sG44cg01BBO6!#]B$!tv%!#:S$ig01CH!vJ&!#:W2!sx%iQ4dO3S4j!v=0!#:l5!|9/!{S/!#4n%!{&&S4k!{,>!#7N3`!#d,0P!#7F4l!#7F&l!#7F$mg01DS!#f83Q!#|a14!#}%/4!#}%&|O3S4n!#7Z%!ty'!un'!#6EFmO2S4o!#6E14TO2Q4o!#6E3m!#6EAn!#6E'p!#6E/mO1Q4p!#6EZ^!#6EH\!#6E1CO2S4q!sJ'!#6E6D!#>|$rO2S4s!#6B,t!#6BB!#8#$S4u!#6B8s!#6B'v!ym3!sK&KQ4E!#6&%wO4S4xO4S4yO4S4z!#g#@!#62&!{D-f0O5!{i$0g01E?Q1AQ1RQ1?!$5U%4S4{Q1=!~D$FLS4|Q2dp-!#Ki%!s2%i2F2mspB112F!w|$!sG,O1S4}g01GGS4~!s?%!sH%O1g01Gn!#Mz'g01HLS50O4S51O4S52Q3<!|2%4|Q3eg01HjS53O1!tN5!tH%!#Jg%54Q2VQ3eQ53!|?$55Q!tH'!sZ5Q4}Q52O4S56Q3<g01IiS57!sd'Q54!s{'8Q4~!s=-Q55Q56O4S59g01JVS5:Q58Q!s4$KLS5;!sR06Q5;!tP<52!sD+Q51g01LC!s1$0g01M4O3!yk%O3Q3<O4Q1Vg01MeS5<!t0+1VO2O8Q1XQ5<!t401XO2!~5$z!~5I!#C;'!z~-!z@/!s+&!#F<04{O2S5=O2S5>!#CF$5?Q2JQ!zV$5@O4S5AO4S5B!tRGS5CQ57g01NQQ1wQ1:O2S5DQ5D!tG$SQ2R!$13$5E!s7$RQ1EO1!wi'FQ5FQ2di2G2ro!v{$GS5G!#O5$S5Hi2H2rv!s5$HS5Ii2I2fc!s5$IS5Ji2J2p!s5%JS5Ki2K1F!s4$KS5Li2L1R!s4$LS5MQ4~Q5DQ5LQ2Vg01O=!tb&NO1S5O!sD'KQ2VQ5DO1Q4~Q1:Q5J!#9]$O1S5P!zP$SQ5I!{r$S!sK%5EQ5H!s\$EO1S5Q!s:$FQ5G!s:$FO1S5R!s:&2dQ5R!|V'O4S5SO4S5TO4S5UO4S5VO4S5WO4S5XO4S5YQ5:Q5MQ5YQ5;Q5NQ5LQ5X!s2$!tx$5WQ5;!ts&5V!zM$!tk$5U!sJ$!tf$5T!s2$!t^$5S!s2&2d!~'-OjS5Z!t`&!s$03!zC%Q5BQ4|!su$NQ5Ni2M1r!vs$MS5[Q!uf&N!s%$OQ5OO4S5\!zP+O2!sb$N!se$[!xa']Q!w7&EQ!si%5\O4S5^!s]%O1S5_Q57!s]$]!sZ'`!t6'!sc$5^O4S5a!v?$`Q5a!v?']Q5^!us'[Q5\!s>'!tk%ZQ5N!u]%S5b!uX$5_O4S5cQ4tQ5<Q5N!u%$O8Q1k!s6$EQ1kO2S5dQ4yQ5A!u~'!u&&!|z+!u\,!tk&Q5_Q5cQ4v!s|'v!s|$2G!s|&2GO2Q4xQ5@!u^'EQ5[i2N1!{P%NS5ei2O1l!s4$OS5f!ut'e!ut,g!ut$fQ5g!u\'e!tI$bO4S5h!uS$Q4SQ5?!tk'e!tk-!tD%e!v|'iQ!su&!s/%!sd%O4Q2H!u8&2HO2Q4RQ5>Q57!z2$Ei2P1a!to$PS5j!|>'EQ5PQ5QO4S5k!sx$jQ5k!zf'E!vW$Z!|9$!yx%3!x_$Q31Q5=!t$$0Q1!#^n$3S5l!s{$0Q1!#[y%O1Q5PO4S5m!t$$lQ5m!t$$!sH$5PQ5Z!st$!t$%vQ1=Q4{g01PY!#Hu&0!{X$Q!#lA$Q4{!#s,%O7O7Q2IQ2I!ud'IO2O>Q2JQ2J!wy'JO2Q4wQ4w!xB'wO2O=O;O;!$Gp$1F!s?$Dp,1FO2!#E\,!s0,5<Q!#H`0!$HN&fcQ5<Q2S!s1$O2Q1k!z@$dp,1mp,1m!t$$Fp,1mO2!#EZ+!s-&!sB$!#73'2OIO;i2Q5lemm!#r0$Qg01R3Q3MQ3NQ3OQ3PQ3QQ3TQ3WQ3YQ!#qW&!#_1%!#p1%Q!#p&%Q3gQ!#oX%!#k5;!#hK?!#i$${Q3tO3g01SHS5nQ3y!#h[%S5o!#l<Zp!tGBtQ3zQ!#kw'S5p!#kM-!s`B5n!s`,O8O8Q3~Q4!#e/$5!#iB$!#i9$!v~$8!s+$9!s+$:!vg,!z/$Q1]!#c[$!#bP$5q!#hX%<f1f2O2S5r!#{n&f2f3O3!#gi'!#go7f0!#hs%IO2Q1?fIf8fBO!t`%>!#g-$!#g:-!#g/$!#g#$!t3&CQ1?O3Q3KQ10f!#dl$@f0O!#k-$3f<Q1?f0O6i2R1H!s_$R!|A$So!$&j2!#M]:!#?,%!#Ua/!#>|Bsg01U5S5tQ!$<Z%1UOS5u!s4%Q!s/~!s/7!#?w$!#i}%!$=~I3Q1:fNO2S5v!$,]Q!s`$LO2S5w!#J{$5x!#L>1QO!$Da'!#L;6R!#b_$S5yQ!$H-OMO2S5z!$,n<5y!$,n3!xI%!sH&!#[G&OO2S5{!$,L2!#F3E!$VQ9>f=f<p!$VK'Q5=f;f:f9f8!$Ui$p!$UeUf4f3f2f1!$UY%!tk4f0!$-}-Q1;g01UiS5|Q3dg01VmS5}O1p,1mf0!sF'WoS5~Q1V!s<1Y3S60Q1Vf0O2g01Z7S61!s5$Q1A!#NW&!ww&62O2i2S2m'!}2$SO2i2T2t6!s4$TO2i2U2t5!s4$UO2i2V2t!#u:$VO2i2W2t!#[-$WO2i2X2a!#49$XO2i2Y2a!sl%YO2i2Z2a!sl%ZO2i2[2a!sl%[O2i2\2a!sl%\O2i2]3a2!t[%]O2i2^3a1!s5%^O2i2_2t!#Q=$_O2i2`2t!#3:$`O2i2a2t0!s4$afBQ!}}'!}o~!}ok!{g+!}ePKO2S63!}e%6!#o$2P!}eAQ!xl'5!}eB5x!}M865!}MC5v!}CmP!}C~!}CJ62!#XL%S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^O!{=+!{7%p,2t1!{+~!{+8!z{Ww!z{WJO2S66!z{&7!z{+5{!zt?P!zt'8!ztB6!#9C868!ztDz!ztmO!x0$!zw~!zw~!zwWp,2t2!zo~!zo/!zfV!#6%%!zfRIO2S69!zf&:!zf,v!zf?O!zf';!zfC7!zf9;!zfDw!zfmNp!$pL5!zi~!zi~!ziCQ1\!z_~!zVZ6!zVWHO2S6<!zV&=!zV,z!zV?N!zV'>!zVC:!zV9>!zVC63!zVmM!zV:Q1\!zW~!zW~!zW6Q4Y!zOx!zFW9!zFWGO2S6?!zF&@!zF,w!zF?M!zD%AO2S6B!zIC=!zI9B!zID6!zImL!zI=Q6A!zJ~!zJ~!zJ+!zBr!z9W<!z9WFO2S6C!z9&D!z9+63!z9?L!z9%EO2S6F!z9C@!z99F!z9D9!z9mK!z9?EQ6E!z:~!z:}f@!z1f!z$W?!z$W!yD$G!z$&H!z$,6!z$?K!z$%IO2S6J!z$CD!z$9J!z$D<!z$mJ!z$?IQ6IfH!z$~!z$sf?!yx]!yoWC!yoWDO2S6!$1E%6L!yo,9!yo?J!yo%MO2S6N!yoCH!yo9N!yoD?!yomI!yo?MQ6MfGfF!yo~!yoif>!ygT!y^WG!y^Q4q!yT&O!yT,<!yT?I!yT%PO2S6Q!yTCL!yT9Q!yTDC!yTmH!yT?PQ6PfFfEfD!yT~!yT_f=!yLK!yCWK!yCRW!yC&R!yC,?!yC?H!yC%SO2S6T!yCCO!yC9T!yCDG!yCmG!yC?SQ6S!yA$CfB!yC~!yCUp,2t3!y>B!y5V!~z&!y5ME!y5&U!y5,C!y5?!$z^$6VO2S6W!y5CR!y59W!y5DK!y5mF!y5?VQ6V!y3%fAp!%NlZ!y8rp,2t4!y09!y#WW!y#R!$L&$S6X!y#,G!y#?!$cW$6YO2S6Z!y#CU!y#9Z!y#C4q!y#mE!y#?YQ6Y!x}%f@p!%Tm_!y&hp,2t5!xz0!xqWE!xqH4u!x`,K!x`?E!x`%[O2S6\!x`CX!x`9\!x`DW!x`mD!x`?[Q6[!x^%f?p!%ZOd!xc^p,2t6Q5t!xR35C!uR>C!uR>4rQ4r!uP%f>p!%\{p!uUMp,1mg01[<S6]!uH's!uH>B!uH?YQ4Y!uF%f=!uH~!uH$!yv1S6^O3Q1;Q5|Q3dQ!$0e&p,1mO3S6_!sA$!$0e&!s<'`Q1;Q60!s<&O2S6aQ61!s5&!$0g,S6bO2S6cO2S6dO!%$R$dQ6^O2Q6]Q6_Q6dp,2MU!s4$`Q6cp,2WM!s4$aQ6bp,2MIp,3BUF!|A'!s$AQ!%em~!%em<Q5sOHeO4O2OBi2b3sfEpB212bOB!s-%!s+$2!$=T$!s2-!s8+012!%BC'@Q2YO3Q3DQ3CQ!%<63Q3I!sF$!sZ$!%;]4J!sc&!%;E4L!s]/0Q3GQ!%#b,44!s^%!%#W145!s=$g01[WS6eQ46!$U{'6fQ6eQ48O!%?5&49!sR$S6g!$Y'%6g!sH$;!sY'g01\0!%#5>!tj$1i2c1x!s1$c!t]&6fpB1121!s+$cQ4=!s~$>O1g01\Qg01]iS6h!#7k%AO2S6iO1S6jfAf@!#8/%6iO2!$:f$f;g01^I!$Vp$_4S6kQ6jQ6j!%&+&g01_SS6lQ1=!s\$S6mQ6m!uz$`0Q6k!vp&6kO1Q1DQ!$Ls&6kQ6kg01`U!s9%Q1Df1!sI$f0O1!t'%6k!%&q$g01a2!v#%!wW&!$7^$c!tX$mg01aU!un$k!uw'hQ10f0!v3'D!s:$l!xh%!#4;$cg01b:Q6iQ6i!%C5%6iO2O<S6n!s|%Q6nO<!$K7$g01bgQ1=Q4FO2g01cIQ1;!%?]%4F!%Ck'!uz%4FO2S6oQ4FO3!%0G'4F!%D<-6oQ1=O3O2O2!s['XO2!z?$!$LH8Q!$LB6fQ10f1O2!$LI+!$J/E!%75&!$J'@!wz&10f0f0O3!$I;$f0f5O1!sM$>!$Hd,!$Hp%i2d!%12%!sI%di2e3z!%1V%ei2f3H!s3&!%5q$BO4!$O4:g01cc!%D`&Q6e!y7'Q!$KF$6p!|Q%10!sJ$Cg01dDQ1Qg01da!%E?'6qO2Q1R!yH%!|\&e>!s|+!%Db%!sP$rQ1T!sJ,e!sJ0!tB$2!x]'Q!sx$Q1<Q1R!%V`$2!s_+fL!u%,p!xW'q!u%$!sJ+g2!sJ51RQ1O!sJ/Xg01h!%GX+6seQ6sf4Q2QQ3ZQ!%E7%Q!yS%reO1Q1Tf1Q3VQ3Uf9f!y%$!x4$PQ3UQ3X!$X+$f:Q3\O1!yb&!$S%Vg01i@!yw85oO6!%?uwy!%?$/S6tQ!$R_0!sz96t!$S[Du!$Ry,!$R{K!vX&5qg01id!$i`&!%;z&1O2Q5r!yB%41Q1N!%;n$O!%;^;f0Q1?fPf?fIO4!|e-!$R]%i2g2z!%;G$gi2h2H!tl%!&#M+fK!zb$fKQ!&#w$ei2i2H!sp%ii2j2H3!s2$ji2k2H!#<$$ki2l2H!}X%l!sv%!s+$!#<R$!$Sy5f9O;!s0$!#<zAn0112E01!%Y<$!$T<$!sJ+EOBOBi2m2A!#=t$mi2n2HN!s`$ni2o2Hi!s2$oi2p3x1!w;%pi2q3x1!$I|$qi2r3x1!$I{$ri2s3x1!$Iz$si2t3x1!#8e$ti2u2x!sL%ui2v1!s~%vo").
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
    ltac2:(KReplay.run1z (kr_t_F_memchr ()) [] "#-YHp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g01_4S10g01jAQ10g0000S11g000NS12g0011S13g001OS14Q!s%1g0024S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<Q!s%'g00I3S1=!t>$1]iS1>g00?^S1?g003nS1@Q1;p,2a2O2S1Af4O2O1S1Bf5O3g002YS1Cg0034S1Dg003PS1Ef5O2g009TS1Ff5Q1AO!sc$Gg004XS1Hf6O1g01[WS1IQ1=Q!uZ$:0S1Jg007<S1KQ!tE+0O2S1Lf7!sx%6S1MQ!uN%NO2Q1EO3O1S1Og00]=S1Pg00;]S1Qg00<ep,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fc!th$p,2a1!v9$p,3bufp,1mOGS1Rg00E9S1Sg00>6S1T!tW7f7p,2t1p,2t2!tc,g00?8S1UQ1;Q1KQ1Lf8O2S1VO2Q!s;&J!v9,1O2S1WQ1M!xr':!xj%XO1S1YO2S1ZO2S1[!sa'?Q1Af8O2O2f6f5Q!t4,V!sj$5O1O2!t7,!s8'S1\f4!vKY2t3p,2t4p,2t5p,2t6OOp,1F!t1-!zx&@;S1]!{71]!s+4!sA/!{M&^O1S1_!s2%`O1!s/%a!s/'bO1S1cO1S1d!s9%!s=%eO2S1f!x6$g00@`S1gQ1<O1S1hp,1mg00ABS1iQ1QO1O7O3pB1000!s+5i203x17pB1120i213x14!s3$1i223x13!s3$2i232x5!s2$3i241i!s1$4S1ji251kpB0125Q11Q!}M-!{|$0Q1Bg00j=S1kO3Q1GQ!|I%Q!{V$5hS1lQ1CQ1DQ1EQ1LO2S1m!s7'KQ1Lg007YS1ng0089Q12Q13!|J&oO1S1p!zt%O2S1qO1S1r!|q$8Y!w^'!w%&s!s6$:O1S1tO2S1uO2S1v!t6$!tJ+AO2S1wQ1FQ1AQ1u!y]%!sD+!zD$x!sD$ZQ1Y!~k%y!s,%zO2S1{g01jbS1|!um'>!zk&9O2S1}O1S1~Q!uz%!#33$1_SS20!t'$}!~e&S21g01`0S22!si$1!sr%O1Q1n!s]%O1!s?$0g01`U!s9%Q1nf!s>$nf0O1!t-&0f1f0O3g01a2!s1$2O3i261y!wp$6i271x!s1$7S23Q1~Q11Q!t[$f0O2!s?'4Q1}O1g01aUS!xL&!tc%1!uT$1f0!sP%Q1nQ24g01b:S26Q1}Q1}g00H7S27!sS$}O2O<Q1kQ1EQ!s9&EO2S28O<f4O4Q21g00bOS29Q!x5$2:!w='rO2S2;g01bgS2<!s9$!vs$;O2S2=O2g01cIS2>!wp$F!t-$=O2!v7&!v|%2=O2S2?Q2=O3!xA+2=!tQ$!sO'?!#7+$2O2!s[&!t4%<!xs%1g00c4S2@Q1W!xj$S2A!to'WO2!s1'YO2Q1x!|k/S2Bg00ceQ1sQ!z7$2!tt'1sO2S2D!sa'tO2!s?'uO2S2E!sf'F!s/'G!sQ'!s_$Hg00dMS2Ig00di!t,%f1O3pB0!~2$82Ha!wb$8S2JQ2HQ2I!sf'!t-$K!tt+!sI$Lf1Q27g00eMS2Mg00f3S2N!t='O2Q2DeS2OO1S2PQ2Fp-0!s%%!x{'1g00fTS2Qg00g4S2Rg00g`S2Sg00hLS2T!sI%i5S2U!sW$kO2S2VQ!s?&1kIS2W!s1%l!w6%1lSS2X!#7d&2YQ!s_$g00i^S2ZQ2ZQ1k!~9$2[O2S2\O3S2]!sK%!sC+2S2^O3O3g00j\S2_!~y$kHS2`Q2RO1!s?$khS2a!s5$g00lHS2b!sh$b!t;%mDS2c!}+$f2g00lfS2dQ11f3O2S2eO4f1Q!sF&O4g00mbS2f!s5$g00n@S2gg00ndS2h!s;'oOS2ig00onS2jQ2jg010NS2kg01m1S2lQ!sQ&Q2iQ!sG$Q!sB$0nS2m!sB:26S2n!sB;ZS2o!vn%52S2p!}0,qg013hS2rg016\S2s!sL%3ES2t!sL$4!wB+uQ!s9&5O2S2vO3S2wO4g015US2xO7Q!tM9Q!tH$!sb'^O2S2yg01SHS2zQ2wO4Q2xO7O7Q!uP9!s|Bwg0165S2{Q2q!sq&g011RS2|!s]7f5O6S2}!t>$1gQ2jO1Q2g!tFVyQ2z!tA,!srD!uQ:!tr96O6S2~!tOBvQ2rQ2u!tO&S30!tT/!s~97O6S31O8O8O8g017?!sL,kO2S32g017af0f2!~c%JOS33g00^>S34!#5z$33g018Sf0f2O2Q34O3dg019?!yg%f1O3O4S35i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#9t$=i2>4__x3!s4$>i2?4__p!sP%?i2@4__p!sP%@i2A4__p!sP%A!#4J4Q!#8l-1?!#;T$S36!#8L&f2Q36!#8i,36!|2$f!#8]$!sI%3Q1EO3Q1Cf6Q1Ff!sC&f8!#B4712<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q1PQ1QQ1RQ1SQ!#H&9A!#H&6!#Fo,LfBO2S37O2S38Q!#GH1BO2O2S39f@f?!sZ,37!#GK-S3:Q1\f>!#G>r!#El$Q!#E_$Q!#EZ,!#9y$fB!vu+5!vu$f5!u$$f6f8f<O9i2B7__arith!y=$Bi2C7__sat20!s7$Ci2D!s7%19!s7$D!s='E!sN&1!s7$Ei2F3z18!s3$Fi2G3H!s3&Gi2H4cstr!s4$Hi2I3Hk!t'%Ii2J2AB!s2$Ji2K3Hal!yp$Ki2L2HN!s2$Li2M2Hi!s2$Mi2N2H!#G$$!sD%!#AL$!zj%!zb%!zZ%4Q10Q1j!zT$!#GL5Q2Zf6!#CG$!#GK,Q1lQ1{g01mUf9f3f2O3g01UOS3;Q1p!s%$=g00HQS3<Q1pO1S3=g01njS3>Q!#GE&Q1>f:!#;8%GUS3?Q1p!{l%@O3i2O1b!to$OO2Q!s}-Q3=Q!sk2;!tn$3@O!uH%O!{-G:!{-D;O2S3AO2!{',2=O2f9f8!zy-A!#OF0\f7!zv~!zv1f0!v/<=!v/+g01oH!sB0>O1f1f0O5g020QS3B!s;&Q1qO2g020iQ1Q!t:%L!s\%f?f2g021o!v7&?O2O1S3Cp,3BUFf1Q1|Q!sm%?!sm&Q1F!#I-%?O2!#GU$3DQ!#J]'3BQ1nQ1Fg022nS3E!sa'24!s,%!#IKCQ26f?f?!#I+$!t^$<Q1qQ1r!#I>&!t@$FO<f0O4Q3DQ!#Ln4@O2S3GO1S3HQ2ZfB!#Kj'!#Ho&3GO2!ug$nfBO1!xU-3S3IQ!#Ly>23Q3HQ24Q3G!uDKQ3GQ3G!u4&3G!uG$!td%!sZ$Kf0!tO,!sa%S3J!ti&!t2&0!t2,2Z!t]$nQ3Jg023PS3KfB!u?'!v@&!sa%2O<O<f;O4Q3IQ29fCO1!#H`&nfCO1O2Q2:Q2;Q!#LT-CO2S3LO2!#:a/!s7$!v^0LO2S3MQ3L!#:d-L!#LO-3M!#LO8D!#LO%!tD%fE!t91fE!t81fEO2S3NfE!t6,fE!t50N!t52fFO2S3O!sh$AQ2BQ2CQ2GQ2JQ2LQ!#Jj&!sD$!#Hb$Q!#H[%Q!#H6$1O2S3PQ!#G{%!#BDR!#A~?qQ2{Q2v!#A~'Q!#At:3O6!#BA,3QO8Q32Q35!#@r$!#@f$!#@]$!yE$<!s+$?S3R!#?j&!#VA%!#6n$Sf1O!#P?%!uT%T!#>u3?S3Uf0Q1FfLQ1AO2fLfFO3!#;Q$!#:v$!#;5$!#;&&P!#;;%2!s7$Pi2Q3z!#;_%Qi2R3H!s3&R!#;N$!#;G&S5cstr!#;;$S!#;N$!#;G&T2H!s>%T!{&$<Q3CO2O;Q1=Q3<Q2a!#9^%VO1S3Wg0244S3X!#4z&3C!#N?'4Q3?Q3VQ2QQ1pf2Q2`!s`&Y!y:$3g00^^S3ZQ1<g01:>S3[!#8f/@O2S3\O2S3]g01;FS3^Q13Q1_O1S3_g00BKS3`Q3_Q1Eg00BnS3a!s4%!#3C$bO2S3cO2S3d!#<W%3<!#^c$3eQ3<Q3VQ3eQ!u1+f0!u011<g0259S3fQ1oQ1;g025dS3g!s1%6MS3hQ1og026kS3if0O1O4O3S3jO2S3kQ1hi2U2bsn10112700021112U00!t'%!ua'@Q1of4!#Bo$lO2S3m!#<L&S3nQ!v<$!#;M,\Q3c!|n$!sB&1Q3\!y}$=Q!uK8!sa%!z;%o!uV/kQ1h!ti7mO3i2V1z!tQ$VQ3ZQ3W!x603Q3YO3S3pO2Q3W!tG2f0!t$BW1o!t$$W!uP%g027kS3qf3O1!wj'e!v>%!u&%rQ!v-,Q27!sD+!v\03O2!v^%s!#49$!sK+!t#%O2Q3sO3eQ!x8'Q!x3$Q!x-$Q3iQ3p!x&%g028k!sX$6!v`-3]!vV,f0O6!wN&1EO2g00VoS3tQ3\!s[$!z|,@!t/$]O2!wv&S3ug00U@S3v!x3+6!w|=3u!wrG!uK$!sj=d!sjKg00[JS3w!u&%g00RmS3x!|Y$;Q3bO3S3yO3S3zg01CHQ3]Q3_!s>$!u9'g02:9!tF+z!tF'!ta$j!x'$US3{O5S3|!u+1|Q3sQ3ee!~k$:PS3}!#D~&!#D{8@!#D{CAO2S3~O2S40!#M'2AO2S41O2S42f?f>!|d-~!#M-/43Q1\f=!#E6~!#E6'Q3`Q13Q19O1S44!tU$]!#mB3!#mH'!sA2!#mo-!#i`$45O1S46!s2%7!s,%8!#mL'49!#mY+!s9':Q3aQ44Q4:O2O3S4;g02;Gg02<3g00JoS4<!tr&!t&%=!#jy&]!#o&,4>O1S4?O1S4@!sv$!sL$!t=$!s{$AQ3`!s;'6O1S4B!sL&4BO2O3Q3bO5S4C!t%$!sF$DQ1Sg00F;S4EQ1<Q!s+@g00Fh!#8#$4F!~X%!w?%2Q4FO4S4G!~m&43!s9&!sK,!x^$H!st'!sd,s7!sd+I!sV-gpO2S4J!tR1!s\-!t/1Q1[O2!sL43s11!sM&O4S4K!t,-raO2S4L!u_7!se&f=!u93s!{8$M!t[69!u9+N!sV'f@O2S4O!u6<5!sY+P!sW&?O2S4Q!sQ5t4!sQ+RO4O4O4Q1h!wn=!s_&Q1\!u640!vB62s8!vA-S!tD,!wF$T!u6<!tc,U!t?&42!t,7t!wo'S4V!u2$!sh+!t/$W!u9>p,2s2!sd+X!t5'0!xX90!sP+Y!z5/!wz$Z!t-<!zy,[!vV'p!#;8/0O2!#Kf%OS4\f4O1S4]!u_8!x@,^!wm%O4!#z]5!~0'dO1S4_!~~+2S4`!#Rt8S4aQ27Q3<Q12Q4!tN$bO1S4cQ3?Q4bQ4;O2S4d!#<~$4cg00IMS4eQ1QQ1fO2Q4dO3d!sh$3Q4<O2S4fQ!#bG%0KOS4gQ4;O1Q4<!sM'<g00LOS4hg00LoS4iQ1!tn$jO1S4k!tD$jg00M[S4lQ!sD$Q4CQ4DO4O2S4m!tW&kg00N;S4n!t,&mO3dg02<_!tg$!uS%!#:c$wQ1;Q40Q3yO3!#:n+{Q4]!#3x$P6S4oQ4hg02>0S4pQ1<Q3=!#qe%4qO2Q4lQ4pQ4qg02>Yg02?BQ4=!we$Af0!|8=!s+%!#4a&3:!|>'4HQ4IO4Q4JQ4KO4S4rQ!#30@>!s`+MQ4NO4S4s!s@&AO2S4t!sV'PQ4OQ!}{'S4u!}~4SQ!}$,!|e'39O2S4vQ!|M%S4wQ!|C3!|$'3!~$$YO4S4xQ!{Z,[Q4QQ!zR,O5!zT$!w=%1f!z]&4DO2S4yO3!zC'!sM$mO4!#TK&Q4og00Q>S4zQ4aO2S4{f0g02@2Q4{O1O;!#Gg%3[Q4!#Bi$S4|Q!#E?$4h!s/$!z;$}Q4l!s4%f0!|w05!#>P$~O4!sH+Q39Q4~O4S50!#Hx'51!#Hx241!#Hx&!sB&1Q4!#Vb$=Q!t=-Q3o!ss$Q!ss+VQ27!sH042Q3lO4S52!#Xv$4!#q{$Q3tQ41!#EM642!#EM+53Q3v!t[+6!tL353!t&$Q52!#Bs%!tG0|!sC-g00RES54g00DMS55!te$yO3S56g00T6S57!s9$!#DG-!t806!ss'Q4}eO3Q!#Cq'!y#&!z6/!yd/!yK1!#6l%\f5O1O2Q!#5'1!#4\8Q3`Q!#B:5]!#A}3!s8+`O1O1S5!#Ap+5!#Ap45!#Ap&5!#Ap$5;g00CaS5<Q55!#@~+1]Q1^O1S5=O1S5>!#AT+5!#AT%!sQ-_O1S5?!sI&5?!s}%@Q3bO4S5AQ4DQ1S!|s1!~b/sQ!~20vQ!#=/5!vwD~!vs0S5B!#8{7]Q!#8s+S5CO2S5D!#8v8!{3$!#8c&5;O2S5!#[v%4cQ!#8^$4`O2Q5EO3dQ!#8S&Q4gQ5!#8N/!#81&Q!#8+'!v/$O4O2S5F!#8+&Q4n!s^%5FO3dg00NlS5G!zF$}Q4oQ4z!v`4!s+5!#6y&!|d,KQ1Lf!u\$H!#JG-!#7@:5I!#7@;4Q!#7905J!#79%BO2S5K!x,,!s<$g02A;Q!#4E%O3O2Q!#BJ;!#7J6!u7%3L!~g%L!#7R&5M!#7R;!sX%5H!uR%YO4S5N!y<5g02AX!te1!}=1!x{;O2i2X1tpB012X!~y-4!|@$9!#<Z$!#5d%f0O5!#3&+!zF&!t#9!~>:4!~M4!#Mp4!s;/!s/'5=!{?'O!~M/P!~`3!s$3S5Q!~p'Q!}q%Rg00WPS5Sg00X<S5T!~J&!#M;-!s~$!~e1]!#N%$5UO1!sN-O!sN,13!ts$S5V!}J01]Q4>O1S5WO1S5X!td'YQ3aQ5VQ5Y!td%ZO4S5[!#3T%!vw&33!#@d$XnS5\Q1;Q4~Q1[O3S5]!#DX9!vd2a!v09^O2S5_!si7!s]%cO1S5`O1S5!sg+S5bO2S5cn010!s#$20000S5d!#3gFRO2S5e!#3g15DO2Q5e!#3g3R!#3gA[!#3g'f!#3g/RO1Q5f!#3g$Y[S5g!|'$!#3d6!~h/5JQ!~?/5L!~'6!}Q/!}07!#@%/6!~6%h!}64f0!}5;!}0$6!x\%Q5]!#BM%5DQ3xQ5V!s2$ZO3O3!s?,4yO3!wP-101Q5dg00[oS5iQ5]Q5CQ5^Q5bQ4D!y{$Z!#o^%5^O2!s1'bO2O9O4!t@$3!#Ik$f0O2S5j!wT&!z2%5h!z2$f0O3!tq$!sA-!un/8O2S5kO2S5l!sV,!#z#-!#51/!s+5!#8-9FO2S5m!#8-E!#8';5K!#8'/!#8$%E!#NU+P!tH1?Q1AfF!#cB%5n!#8'J5n!#7p%!#7mBm!#7m'!y`B9O2S5o!sT%!#7p0!y@$f1Q5_Q!}H3!#{t:i2Y2KbpB112Yf1!x4<7!t=$!#3j$pQ34O3g00_YS5qQ11!#FG%5lO2S5r!#iV&!sH$<S5sf0!sG&1[O2S5tO2S5u!sj$!#Gh$f0Q5kg00`5S5v!s1$2B5!yQ$Q1=Q2Mg02C;S5wg02CaS5xO3S5yf0Q5yQ5qQ2MQ5wQ2MQ2Mp-0f0g01idS5zQ2IQ5zi2Z1cn0112Z0003!v/%i2[1e!tJ$[g01gXS5{Q5xf0O6Q5zg02DGQ5z!$GA$212Ti2\3Heq!s3$\!#L7$g02D!#hl%O2dO3O2S5|!#e5%3Q5sQ5kQ!u_%}!u_$Q!vF%5t!v;+Q5s!vy&:O2!|m%~!v211ZQ5vQ1Zg02EB!$Eb$!$#8+F!$#8,3O!#}o$60!$#14Q!$#+$F!$#+$F!$#+KFfF!~m%!{X$!$#+&3FO<f7O4Q60!#~y5GO2S61O1S62Q2ZfI!#~y361O!#~y&I!#~y163!#~yB62Q24Q61!#~yK61Q6!#}m&61!#~y&IO1Q!#~a$IO!#~a@Q3KfI!tz'!#~\'I!#~\'BO4Q63Q29fJ!#~\-J!#~\9JO2S64!#~\164!#}J0!s7$S65Q64!#~\,64!#}M-65!#~\8KO2S66O!#~_,!$#r1f!$#q1fLO2S67f!$#o,f!$#n/67!#~_2M!t,&!#~\8!#~V4!$GU$!#~Q+!#~:YrQ!$FL%YO2S68!$Bn&!s^@68Q2{g014!$$^$!sf%sO2S69Q1;O3S6:!$El+!#~b9!$?0,!tH$;!xU$Y!$V-%f!#|e$!#}}5!s+$P!s+$Q!s+$!#}d/!s+$!#}[/!s+$TO3O2S6<!#3M/o!$W2$6=!#3M$!{W&C!sH+!$@n%6>!sF&!$@q$f1O3S6?!#]u%6@!s>&1f0O3S6A!sd,2f1O2S6B!sd$S6C!sX%Q6C!sX&3f!}S$D!s>%g019^!t@%f1n20!#9W&120!#6W&]1m!}>$]i2^1n!s1$^S6E!u/&6!$AI$]!s+$^S6F!#8i%of;O2S6GQ1Z!u1%H!z@'GQ1ZO3S6Ig01\Q!#3r+IO2S6JO1S6KfIfH!#:J%6JO2!#:U/!$U%%!#>y0IO2!#>v-Q1\fEg01^IS6L!#5&%6KQ6K!#4l2!}x$MQ6MO!#4[DKQ6M!#4VJJQ6J!#4V&JO2O<S6N!sh&6NO<!#8C+I!$8U3!uA$rO2S6O!#8J;I!#8J$I!#8JKIfI!#8J%I!#8J2:O4S6PQ6O!#8M/64O1S6QQ2ZfL!#8C,65!#8;%L!#8;2R!v^DQQ24!s~$!vcK4Q64!vc'4!#8;&L!#8;'L!#8;EL!tz'!#8;'L!#8;'EO4S6SQ6RQ29fM!#8>-MO!|Q$T!#8A5MO2S6UO2S6V!#8D0U!#8D2!sK$WQ6U!#8D-U!#72/W!#72'S6X!#8G/N!s;%YQ!#8G'OO2S6Z!#8J/O!#8J1!sI$[fO!#8J,O!t>0[!t>-\!s[&PO2S6]Q!#8P=!$8'5!$7y-!$RKBz!$7K+!$6v@!yQ'1f0f0O!$i,$<f0f7O1!#7;q4Q!{W%!xl0!x]+6VQ6XQ!wB%6ZQ6\Q!v>D!vA6!$\v%dQ11f!w7$^!$\Z-S6_!$;[Y3QQ30O7S6`!$:q'6`!$:qG=!tx&1CQ3SQ1Ff0f!$&L$6a!s:$TQ1Ff!t{&bO2S6c!$Ro4f0Q1AfVfP!$:n<!wZYfBO;!s0$Y!s6%!s2-Y!u4$Y!#;$&pQ4<!#HL+!#Ka+Q5u!s@$!#KG,Q!#I7-}!s^0!#I+-~!s^11ZQ!#=H,6=!s^%1!#==06>!s=&IQ6?O1!#=,&d!s7$AO!t&'6B!sM$S6e!#<u&e!sH$D!sY'g01\0!#<n>!te$6!#5r$S6f!tV&6d!wV$6!s+$7S6gQ6H!t#$IO1g02FMfIf<!{Lp3RQ!$@d&V!$@d$!xtxf;!$7G$HQ1KfI!#9Y,1!#nm3!#V\QJO2S6h!sx,S6iO2S6jO2S6k!#VeP!#VU$F!#x+1!s=&I!#Vl:!#I~$lO2S6m!#x<+6n!#VkA6m!#g]&6o!#VnA6hO2S6p!#VqH=!#YW&^O4S6q!#gc-c!#qzV!#q}-!s5$!$4e+O1O1S6rO!#b{26s!#f,%6s!#?'$tQ!#qr-!$3j'1MQ!sd$!#e{+!sA/47!sA,3_!xO'Q!$Dx%!#@2-uO4S6v!#q|/!wE/!v~86k!vk+6qO4S6w!wR%x!#qM9!#du+O2S6y!#daE6tO2S6zO!#da1cO2Q6z!#da26t!#da@!uU$O!z$${O!#da,!s^$6{O3dQ5G!xy$<!#qEbK!#HB-S6|O2S6}O2S6~!#qK870!|_BG!|_9JO2S71!sS'!|b2!#eY$7!#qN$S73!wc$7!#`OB72!#`O=r!|LG>!|L/75!|L-!xb;!#fz%X!#p{%6pQ!$C#'6uO3S76O3S77Q6jg00SXS78Q1<Q77!w=-@!sS$p!#LZ16jQ57!sv$_!sp$Q3vQ!#5?-O6!#q~-!zw&!tt9!~BF!#r21!~W2!s//!s%15XO1S79O1S7:!~a-7;!s3/<O!#3%27=!s95!#}Y$4Q7>!~5$7?!#3</!#}U'1MQ!sd$!#3<+!#~;-!t:$!#3</7;O1S7@!#3?%7@!t'%AO4S7B!#3:;!yu8!|=264Q!${P'O2S7CO!z=/!#3W$!$7x<5`O1S7D!uw+2S7E!#3\E7?O2S7F!#3\16yO2Q7F!#3\27?!#3\@!uw$O4O2S7G!#3\-!s^$7G!#3\>!}BD3r!}B=6~!}B+75O4S7H!vJ+!u{;!|u3l!|u,7AO3O3S7IQ7CQ!|m&I!|m4lO2!wu/Q7C!|m$l!y'$A!|m&!x@/!|m$!$Ri%G_Q6jQ3^Q3_!yo,4>O1S7J!yo'J!yo%KO2S7LO2S7M!vX$=!$4i,g02HgS7NQ1JQ6|Q!#w]2!s%~!s%dX!}f3!s$~!s$&S7OO2!vv%2S7P!$Vk'!$7Z$1JQ6iQ1uO2!#Ii%!}Q+7Nf0!s]&Q!s]+VQ!$^p$!sI'!sf&!t10QO2!yD'jO2S7Rg02IEQ6i!$7r$!t10Q7R!t2+Q!$7I%!sE1g02JV!s4$L!#9K%!sO/7M!s5&54g02K<S7S!yy$!{;+KO3S7TO3S7Ug02Kh!sD$_!s>$!t[+7UQ7QQ1<!$7\574!#4{Q6!{a,S7VO2S7W!#4~/7HO4S7X!}]@!$7vH!s2+!s%74?!xm,Y!y$5Z!s95[!#9,&[!}7%\Q5<Q7S!$8707O1S7]O1S7^!#8z,Z!#9=/1MQ5WO1S7_!sI-Y!sI&7KO4S7`!$895!#A6BQ7P!#A7271Q!#@a$Q1hQ!vr+!#EK4!#8m0a!#8mF\O2S7b!#8m17EO2Q7b!#8m3\!#8mA`!#8m'c!#8m/\O1Q7c!#EKnL!#EK/7d!}G%e!#EH9f!w8=r!#EA6KO2S7g!sL'!#~k6LO2S7h!#D%$RO4S7iO!$7sP1KQ7h!|Q/jO2S7k!|Q+S7l!#;O57e!$7s$7m!#EnA?!#En,!su%n!}@'a!#;wD7SQ6}Q7TO3Q7P!$7f$!#:w%M2S7og00ZeS7pQ!~Q$!#:S5N:S7qg02NWS7rQ1EQ7jO2!u]%s!$H8'7t!$H80EO2S7u!su+Q7of0Q!v0$!s[,!sX07qQ7r!#7#%7uO2S7v!s4'WO2S7w!tB'xQ!t:&1Q1E!#8L3qQ7r!$$V'7k!vW$1!tD/V!sb&7V!sb8!$rq%!t9%y!s]/!#98/!sQ&Q7V!sR'zO2Q7wQ5vQ7Vg00aHS7{!t3$!#m'&K!#m'3KO!#m'%7|!#m';K!#m'$K!#m'KKfK!#m'%K!#m'2<O4S7}Q7|!#m'/7hO1S7~Q2ZfN!#~H37hO!#~H&N!#m3180!#m3B7~Q24!t-$!#m3I7h!|U$7!wf$h!#m3&N!#m3'NO!#m3DN!tz'!#m3'NO!#m3&GO4S81Q80Q29fO!#m3-O!x3$8!#~N6OO2S83O2S84!#m3/83O!#m30!sK%5Q83!#m3,83!#ks-8!#~Q+S86!#m3/PO2S87O2S88Q!#m6'QO2S89!#m6/Q!tD1!sI%:fQ!#m6,Q!tA0:!tA-;!s[&RO2S8<Q1!$~>>!%<a22QQ2RQ2S!%IU$!%Hc+2[O1S8=O2S8>!sB'\Q2VO3S8?O3Q2_O2!#jg&O3S8@!#jl'!#jM[!$~R94O6S8A!s[<}!s@<!s=:!%C;G!$$+/1O7O7O7S8B!%DrZ!%%TE!%DT'8C!sVBuQ2r!%&+,8DO7S8E!ti,!tR[g02O4S8!#sL$s!v&'uO3S8G!$'H%!#M`+3S8H!$+7G8H!vn2O8!#oiH!s+$?!s+$@!s+$Ai2_4__p4!s4$_!{361Cf2Q1Cf3!|A$Cf4Q1Ff0!$+^&5!#<^$S8I!}|&1Ef!s6$J!%DU$1O2S8KO2S8L!sG+Q1KQ1?!%Dr$S8M!#>K,8N!#8C$8N!t-&!%E/?!%E%/!s+$_f0Q1yQ1wQ1vQ1mfXQ1AfOfRO8!#knp!uk$6Q7vQ5vQ1EQ7{!s+$}Q7|Q!#64/!#5}'84Q86Q!#4_$89Q8;Q!#3[?!$3={!%P=,!$3jF!$2oJ!xE%EO2Q2E!$2du2!$a0&1<Q7xQ7zO3eQ7oQ7uQ7WO2g02OW!s3'O6Q7pg01;nO6!#PC$PbS8OQ!#C=$3S8Pg02QN!s6&!s~,8PQ7z!#P28!s+%!#Gt>!#E^,!#S9$7d!#S9/8Q!#LI3gQ!#Gb$S8RQ1hQ!#E~A!#P@<]!#P73!s>158O1S8S!#Ov38T!s95U!#P1%8U!#4<$Vg02RXQ8O!$UM5!sf$!#O{,E!sA-S!sA&5@O4S8W!#Os/!ue%!vq&!#Ib,!#IQ77s!$IH/S8X!#a_:!uz+b!uA%YO1S8!#Rd'S8[O2S8\!#P$E8VO2S8]!#P$2aO2Q8]!#P$28V!#P$@!ur$O4O2S8^!#P$-!s^$8^!#P$nM!#P$/8_!z6%`!#x$U!{/08_!{/1a!#nc8L!#xD;U!#P;'!x0%b!#YfQU!#8n-!$nN$!#P8%8d!#P858`!#P8$8e!ye1r!$P#2!x{;!#Ov-!#3=%kO3Q7s!$`^0!zH&!sl9Q!$`^M!z}-7]!}I3!s$3S8f!}Y'f!}Y%gQ5SQ!$_~'!#ZT'7^!}R8E!s<'5V!#m?%!s/$!sq%hO4S8i!}c&!uV&!$Y_%\Q1;Q8QQ7uO3S8j!}74!uA$!}&%k!tz,lO2S8m!sS6!}O/nO2S8o!$^j18p!}`GgO2S8q!}`28\O2Q8q!}`4g!}`Bi!}`+r!}`0gO1Q8r!}`$!$^e6!{6/!zO/!z>3!|g/!#Rq&!{5$1!#WV/!$^>P!w]+p!$^0'8\!$^I+8h!$^I,8\!$^I68pQ5iQ8jQ8[Q8lQ8n!$^D%8!#Pk&!x3%s!s4'n!$^G%8jQ33Q!$^=18a!y7$!$^=<!#3Y$!#4a'O!#4a-!#3m-!sm,!$^TdP!#5n0t!#4u$u!#5nct!#5n0v!#5n8O!#5n:87!#5n/!#5kP87!#5k-w!#5k,!#5h6u!#}g@!zM,w!zM:Q!$_'&8mQ!}a3!$_'<`3KalpB112`!$_+7!x{2N!x{@S8x!$O5$28!#T\%1EQ7vO3S8ydS8zQ8y!#]D&v!sD$!$O5%!$_M&!t@7Q!t@4S8{!tC$S8|!xD%}f0O2S8!$\u/1!#^7$6!t23!xq$1EO2S90!$]x-8}!t_/f0!sJ&1!$]q08|Q5vQ8|g02SDQ!tV$!#^O+Q!#^O,8:!#^H$92!#^H;QO1Q24!s,%!#^HGQfQ!#^H%Q!#^H2BO4Q92!$]q5RO2S93O1S94Q2ZfT!#^O393O!#^O&T!#^O195!#^OB94Q24Q93!u9KQ93Q93!#4T%93!#^O&T!#^O'TO1O!#^OBT!tz'!#^O'T!#^O'MO4Q95Q29fU!#^L-UO!$]q8UO2S96!$]q196!#]$0!s7$S97Q9!%q5-96!#]'-9!$\_2!t/&VO2S98O2S99!sv$<Q1EfW!$]t1W!t>1fWO2S9:fW!#^@,W!t;0:!t;2fXO!$]t:@!|W,\!#6a/9;!}t%!vB%9;!s1+!|p$9<!v['!}@-^O2S9=!sj/>!sT$!#UW0f2Q2OO1S9?!#S$~{!#Z5%!~f$9@!#S3G9@!#S3S7J!~,%7J!$^y6P!#S;4i2a!%]~%!$Dc$a!s+$!$_2R9A!#4g-8|!#4;%!$^+$Q6EQ6Ff0!#6#2S!#7A8S9CQ!%{B$S9D!yX'C!yX$S9E!#4l+T!#l=3TO!#l=%9F!#4s;!}>$4!s,%!#4sGTf!%`<$1fT!#4s2EO4Q9F!#4s/96O1S9GQ2ZfW!#4i,97!#4a%W!#4a2H!#4aCGQ24!s~$!#4aJ!s%$!#4a%6!#4a&W!#4a'W!#4aEW!tz'!#4a'W!#4a'PO4Q9HQ29fX!#4a-X!#4a9XO2S9I!#4a2I!#4a2IO2S9JQ9I!#4a-I!#3L/J!#4a8YO2S9KO2S9LQ!#4a'Z!#4a1Z!#4a1ZO2S9MfZ!#4a,Z!t;0!%lG2f[O2S9NQ!#4dC_O2S9O!#3{-P!#4g/PO2Q!#4\7a!#5E0Q!#5/%R!#4\0Q!#4U$1!$X+7!#l>-!#fg?!#g_$v!s/'u!$k|&!tM,SO3S9TO3S9UQ2z!sO&!s^+2uO3S9VQ9SO3!$\4G!#gN$S9W!u0&!w+%!%ru$Kf!tH0!yG$Y!v6%!$X[$S9Z!|C/!#f0-S9[f0fbQ1L!$y:%!#5?;!s+$!#54S!tw+Q1LQ1KfT!tW-2!x&,TO2S9\!u</]!#C/'!sb+U!sF/^O!$5O$!#KOT3oO2S9_!$&z89`!#K3Lf0!#G6-!#K/1S9a!#K2%U!#K2:!#>f$b!#K5[98!#K5,9c!#K5@9_!#Yw$9d!#K8D9!#R_:Q8m!#Jw:!#GX$!#9T+U!#9T3U!#9T'e!#9T;U!#9T$U!#9TKUfU!#9T%U!#9T2FO4Q9e!#9T08O1S9fQ2ZfX!#9T-9!#9T%X!#9T2g!#9TCfQ24!s~$!#9TJ8!w~$!#9T$8!#9T&X!#9T'X!#9TEX!tz'!#9T'X!#9T'QO4Q9gQ29fY!#9T-Y!#9T39K!#9J2K!#7d+LQ9K!#9?-K!#8&/L!#9?8ZO2S9hO2S9iQ!#9?'[!#9?1[!sm,Nf[!#95,[!t10!%}G3\O2S9jQ!#95C`O2S9k!#30-l!#95/l!#95:bO!#Q,39m!#92u!#ye'!#8l$nQ2zQ!#yV+!#8SGoQ!#8S/?f0Q9X!#6M%?!#8A&p!#z`-!#8A0qf0fcQ1A!#8A~!y&%Q!#7N$KQ9!$B>-9r!#8'+!sL$1Kf!&]},S9sO2S9!$iB$!#\W^LQ1KfW!t#/uO2S9vO2O2S9w!#\Zb9v!#8N=!#8K%VO!%<S?WO2S9xO2S9y!#8UL9_!#k1&9z!#886w!#\G:7y!#7x%S9{!#7{Mg02TPS9|Q9sfUQ9b!#8}3tO2S9}!w$%~!wF0!x8$:0O2Q1\!vZ0:!#<&/!#9,+V!#9,3V!#9,&:1!#9,;V!#9,$V!#9,KVf!$:m$1fV!#9,2GO4S:2Q:1!#900xO1S:3Q2ZfY!#YI4x!}3&n!#6s$!#98,:4!#98B:3Q24!t-$!#98JxQ9x!#98&x!#98&Y!#98'Y!#98EY!tz'!#98'Y!#98'RO4S:5Q:4Q29fZ!#9;-Z!xQ$:6!#9>0hO2S:7!#9A0h!#7p+iQ9h!#9A-h!#86/i!#86'S:8!#9D/[O2S:9O2S::Q!#9D'\O2S:;!#9G/\!ss,jf\!#9G,\!t70j!t7-<!yq&]O2S:!x6%!#9J6!#Ja&:>!#93&Q!#93:c!#934:?!#930S:@!#96K!$608!${b,!#Y<\!#KI'9SO3S:A!$5q&:B!sdA:A!$6y/O7!$4HHS:C!uf&!$|}$!vg&X!#=#$9Xf2O!#\=-!#:C+:D!$}'$df^!$w5/!#:Ekf<g02UgS:E!#:O&@Q1;Q9~O!&i&$Q!#Z,$9!$|O$S:FO2g02V@S:Gp-0Q:Eg02W:S:H!se0!#5q1!#;K%uO2S:IO2S:J!#G~%!t0-:J!t0&Kf0!zl'uQ1AO3S:LQ:Lg01MeS:M!tD$LO2S:NO9i2b5lemm!&d<$bg02WkS:OQ9}O1Q:EQ:F!v~$t!{j$O2Q!u''Q:HQ:KQ1DQ:!#Us$f0Q!t4$Q:NO9!ss+YIS:P!#8&&Q!#5e$!~r0!~c+:7Q:8Q!}Z%:;Q:<Q!|`;:>Q!{i'!&Wm0!$B51W!s+$YQ2^O3S:QQ2V!$Az%S:R!sS&:R!$B-+O3!%,s1!%,i$eO4!&B>}!#@&$!&,=%2S:S!#bn'}!&^|D!$?g+g02Yi!tSU9n!$8@M9T!%3s/O7S:T!$?>O>!s+$?!wz01CQ8Jf3O2Q8LQ:E!~5$?f2Q1Kf3!#BN,:U!{Q%!#7+&:Uf2O3O2S:V!$>A?!&\J%f0Q1zQ1LfdQ1Af[f^O6!tr$!~hrO2!~9$ZM!}4's!}4$!~6'JQ:0Q!'$`'g02ZgS:!zc$!#ef1V!#8S5X!#ei$:Y!sn$X!sn$S:Zg02[CS:[!s9$M!y`+1S:\!||j!$?VI!#k=J:\O2!#KjA!#8&%:\!$>hDS:]!wkT3O4!y\'ZQ:Y!#J`+J!wK0W!wK6^!w=&_!sV$=Q11!#x=$3S:`!xT,!#JP'Y!#]:-S:a!sd&b!sY$!#|$$!#X<&!t^%_!y0&1ccS:c!so,X!#^'0!yY$!'/z%Q1!#R@$S:dO1S:e!sq'aQ1Kg01dDS:fQ1Ng01daS:gQ!tT&O2Q:b!#O7%!%5}$e>S:h!sE'!#B]%!t~%i!#<^+!uT/Z!uT1j!sT&k!sd%:k!t6&!t/,eS:lQ!sN&!t/$!u0$2S:m!#Bc&N!t/0[!t/1n!t/&o!#>1$:o!#:1%!t/+fLS:pQ!sN&Q:d!v%'g!sy,\!sy1q!}E,!sl+g2S:rQ!sA'!sl+!tg/]!sl1s!sQ&s!sl'Q:gQ!s<'!sa2^!#5'-tO2S:u!sN+:cQ1JQ!#ht%S:v!s}&e!tP,!#W%%S:wQ1KQ!xG$!t:$w!xB'1J!s3'S:x!xM,Q:h!s>'Q!x=29R!sU&y!w~&y!w~0Q:l!sI'Q!wn29m!s`&z!wW&z!wW0Q:p!sI'!wR0:?!w;3Q:r!s<+!w60!}D-d!}D6{!sY&{!w>0{!w>0!si-e!si4!w@0!sM'f!sM6!|z'7O!|z&|O1S:}!ty'!sa'g!sa/S:~!wk&7O!tg$~!ss$!wk&!s3'!wh0!s;%!}2&!uZ$;0!}24!t8$h!t80;1!sT&!t+$FQ;!u-%!x2/!sI&Q1F!u;&2S;!$T`$!s7%!t&-iO2S;4!t,/5!t,&6!xW%;6!xW4!sI&Q:|!}'1!sw$j!t{17!tX&!xn0!s<'!sg+!t`/kO2S;8!sj/9!t`&:Q;9!xl/!s?&!sg3l!tP1!$$O$S;<!xj'!'-3%;=!#6U,Y!xY%;>O!#^^'W!x?&1Y!uV$!s\'?O2Q1Z!x:,S;@Q:h!sF,AQ6;Q1y!sC'BQ:l!sC,!|_%Y!#@k%!s4+Z!w1%1Z!w10S;DQ:p!sc,EQ;>!tk&;?!vp-S;FQ:r!sN,G!sN,1ZQ1W!sN,H!s_$!s=%!{n+LftO2S;I!#4/2!sA$uO2S;JQ!#4--;J!#4-,!s3&S;K!{D1!s>&Q!#9E6fvO2S;L!s_&M!{+&M!#483!sI&Q!#9$6fwO2S;N!sj&!#f#%;O!zi5N!#4B4!sg%xO2S;P!#4L6!s<'!#8\3fyO2S;Q!sD%;Q!zI0Q!#47/!sT$zO!#3z'f5Q27Q2MQ!'2e%!#=&%ieS;RO1S;SQ!%PV+!sD&S;Tf=!s\1Y!s\$6;eS;UO1S;V!vz+f8!vd$f8!'<:&;WfE!sc0!#4<%;0eS;XO1S;Y!sc,@!sc%@!sK&S;ZfMQ!tg%[!sL,H!sL%H!tn+\fU!sL&]!sL,P!sL%P!sL+^!#`4'p+01A!#`72!s;%!#`:%;_!#`::!sb'24!s0+!#^4F!sS$!s'$!#]I$!t<&!#`I0qO4Q;_!$:s4p+01BO2S;`O1S;aQ2Zp+01D!#`V3;`O!#`V%!sF&!#>o,3S;b!#`YB;aQ24Q;`!uKKQ;`Q;`!#_j%;`!#`Y%!tJ'3J!tW,O!#`_A!sM$!u--!#`e&!se'!#`h$|O4Q;bQ29p+01E!#`h,!s6&!$,V6!sA%2S;c!#s51;!%%J%!v\,cO2S;dQ;c!#`},;cQ!#Of,;dQ1!#s@5p+01F!#47$!#`w%p+01G!t?1!s9'!tA-!s9&S;e!s0%!tE+!s5$!tG0e!tG2p+01H!t?&!$rY8!x$'!s%:2QQ2Rg02\PS;f!#Wa3!$ry'!s%-8=O1S;gO1S;hO1S;iO1S;jO1S;kO2S;lO3!sm9;jO2S;m!sE,!s<%hO2S;n!s:1gO2S;o!sg,8>O3!s$'Q!tu,!tl';kO1S;pO2S;q!sB&;l!tS3;nO3S;r!sF'oQ!'>{$!#Yo$!#ZS'^!#ZE,;!'AR%!#Z@&!%a32!s+/!'?+%4!%aI%9O2O4f2!%a]/7O2f:!%aZ+!'?D$!sj/!sL$6O2f5!s2&:!sl$3!sF08!sl3O4S;t!#[i~Q11Q16O2S;!#dc&!$w]:<O6O7S;v!$v1C!s=8g01i@S;w!txV!$AH$OO2S;x!'=W/O6!tZ,!$4wD!#gz%!uh$45O2S;yQ2uO3Q9SO3!$4l'g02]<S;zQ11Q;x!sU&5=O2O3!s3'UO2S;{!$5%'O8S;|!v3YQ!v-]!#?p$}!v-2S;~!v1I;{!$7V+!uc&}!x|'_!uc-1]Q16O1O2S<0!uh/<1!$|$Y3Q!uTBvQ2rQ;}!$FL+!vxZ~!y2O;yQ9T!xt-!v2346!v2%v!uz02!tjD!tH?<0!x'0S<3!suC!yDW;u!y93<4!%%'Z!~v9=O6!xABuQ2rQ!#hL'O7S<5!wcI!%t1%!vA,6!'G-$!s$,!#gFLi2c4__x!%#R$ci2d4__x5!s4$di2e4__x!%kp$ei2f4__x7!s4$fi2g4__x8!s4$gi2h4__x!#nB$hi2i5__x1!#Ai$!'?8$!%$o&!#=5F!#FE'3O2S<7f:O2S<8Q:|Q5z!#Ic%!#M4+Kf6f3O!#V>-!#UX&f;O2f9!#P2,<9Q:d!sj+S<:!sm%f:!#Mp'f;O2S<;f8!#M^,1CQ<7Q1Ff3!#JP&!s_'Q1Kf9!tP$!#]3-Q1KQ<;f5!tG/<!t8,EO3S<=!s6&9!s6$!ta->Q1CfBQ1Ff8!u1$!#A:%f8!#M4,!s+P!#kb6c!s+$!%p}$e!s+$f!s+$g!s+$h!s+$!'d:$!%'U%f0!wW%p+01!#P8$fA!#6i$<?fPfWfOf^fVQ1LfA!#D@%Mf]f@fUf\f<fcfdp+0!#Cx&!'FV$Bi2j!$SA%!%+6$ji2k!s7&7!s7$k!s='l3z2!#mQ$li2m3H!s3&mi2n3z2!{K%ni2o3H!s3&o!#hU9oi2p2H!%|g$pi2q2H!sp%qi2r3H1!s?%ri2s3H1!s@%si2t3H!'HH%ti2u2r!#zm$ui2v2q!s2%vi2w3H24!s3$wi2x3H!$Ue%xi2y3H!'4r%y!sk'z3H!'Ij%zi2{2r!sE%{i2|2q!s2%|!s+$!#jx$Gi2}3H1!v2%}!td'~3H1!uc%~i302r!tp$30i312q!s2%1i323H1!td$32i333H1!td$33i343H1!t9$3!u+%ri353H1!td$35i362!'6B$36i372q!s2%7i382H9!s2$8i392H!x$$39i3:2H!to$3!#3m$qi3;2H!tn$3;i3<1r!s1$<i3=1q!s1$=i3>2H!tk%>i3?2H!tj%?i3@2H!ti%@!sr$!'Sk$TpB012`Q7NQ:^Q7JO2f0!#sV%Tf2O1O3O;Q9c!s;,!#\v+UO2S<@!#\y,<A!sM,!s+$`!s24`!tC0!#~$$8x!%{d$!$iN:8!%|a/!$h_190!%}@-!$hL-91!%}@08|Q!$[V,9!%|Z$Q6fQ6gQ9DQ1IQ9E!%y/[9]O2S<BO2S<C!$;Gc]!#a,$!$;G>S!$;G@TO2S<DO2S<E!$;G'S<F!$LyR<D!$?E,<G!t[%!$Ly:<C!$q0I!so$!$Lv0S<H!$;|&o!%[IY]!%#I5!s8%5UO1O1S<IO!%#F2<J!s95K!%#Y%<KO2O3S<L!%mF/!%Zd-!sd$!%#^+!sA0!&I\$3Q6uO4S<M!&l:6!yiC1KQ9\!'jp%S<NO!&WD<!xG'<HO4S<O!%2S9!%$:,<PO2S<Q!%#\E<LO2S<R!#;t$!%#\+oO2Q<R!%#\2<L!%#\@!u~$O4O2S<S!sx&kQ4n!s^%<S!%2>Zr!}#c<A!}#ET!$Vm;6O2S<T!|u-U!|uP9r!|eA!sR/<A!sR%!|uH!t#$!|u3V!|u&!xk;O!%ow0<BQ76O3S<WQ<N!%ol%<W!z_-!#y3,S<XO2S<Y!sP9!$7n$<B!#D~-O2Q<YQ57Q<B!%z,-!s{/O6g00VRQ11!uX+O1Q<X!|+'K!sQ'!s|/S<ZQ!$,a$<ZQ<Xg02]_Q!$^F+!sQ+3O4O6!%{70!|L&!v=9!%4WB]!#4:9!%?L3!s_04Q7!&yd/S<[!s3/\O1!s$AS<]!#4a&]!#4a$^Q5Sg02^BQ!%zh4!sv$!%hl/18O!&n6,!tK$!%5M+1M!uY6!%}&-!tP%_!%5s%<_!tP%`O4S<a!#5L%!vr&!&n2%2_4S<b!%%R%<EQ1\O3O1S<cQ1fQ8m!%511<!&luF<^O2S<!&lu2<QO2Q<!&lu3<^!#4SAa!#4S'!&lu/!s^$<f!%51;!#4P>!#<D1@!#7|%!#7y>!#3K%!}g'!%5:I<c!%4n%<Q!%5/+<`!%5/,<Q!%5/6<dQ5iQ<cQ<PQ1eQ8l!%5/%<!#kM&1eO2Q8sO9O4!t3$!%4|,!x;,T!x;&!%5%0!sF+9y!sF/!%4ZdXO2S<g!vjE!sx6!#8T61KQ<g!#4}-h!#8dDW!#8d;IO2S<iO!$hS[I!#BX-j!#8qMh!#8qM<j!%4rB!}J6!%4r;3A2K1pB113A!%4q'!xk,b!~H+k!%4J%!yo%!#V[+=!s6-!$In&\O2S<lO3S<mdS<nQ<m!#J?%<l!#I`+<b!%4j29K!#8V$!'A0$1S<p!%4B1!t4%!#Jf,!sj/!w~$!#9F+1S<q!%4Q-<o!tI2f0!sT1r!%4[09KQ5vQ9KQ7{Q9K!$Z3+Y!$Z33YO!#xw%<s!$Z3;YO1Q24!s,%!$Z3GYfY!$Z3%Y!#xh2JO4Q<s!$Z00hO1S<tQ2Zf\!$l:-i!}'$nf\!#xM1<u!#xMB<tQ24!s~$!$Z$JhQ9!%B/&9!%kt'\!$Z$'\O1O!$Z$B\!tz'!$Z$'!#;>$<O<fUO4Q<uQ29f]!$Y}-]O!$~h8]O2S<v!#x51!s7$!#x5-<vO2S<wQ<v!#x5,<v!#vl-<w!#x57f^O2S<xO2S<y!sv$<Q1Ef_!$lO1_!t>1f_O2S<zf_!$Z8,_!t;0z!t;2f`O2S<{!sh$!%kbK!%jsO!%hkD!%gJfQ8G!$N_G8G!%ftk!s+$!%fl68IQ!%f$-8!$1b%8M!%eghf!z=$f`!%egvS<|!#5R19K!#4t0!&yo$g02_RS<~!sQ1!&R8-=0O1S=1!&mV'!%6'$:9!sI/2!#Z%%!#fu$!sJ$=!#ZW$S=!#>f,=2O1S=4!#6=%1000g02_mQ=0O1f0O4Q=!#ZO%f0!|J&\O2S=5!#7v'1O3S=6!$:V+!sA,O3S=7O!'{Y,]!#6|,:=!#6u$=8!#6u;]!#6u$]!#6uK]f]!#6u%]!#6u2NO4S=9Q=8!#6x/<xO1S=:Q2Zf`!#6x,<y!#6x%`!#6x1=;!#6xB=:Q24!s~$!#6xI<xQ<!$iz&<!$iz'`!#6x'`!#6xE`!tz'!#6x'`!#6x'YO4S=<Q=;Q29fa!#6{-a!y>%=!#6~5aO2S=>O2S=?!#7%/=>!#7%1!sK%@Q=>!#7%,=>!#5l-=@!#5l'S=A!#7+/bO2S=BO2S=CQ!#7+'cO2S=D!#7//!$1V1!sI%Ef!$1T,f!$1S/=E!tA-!#>#&dO2S=GQ1!&ffR!%5`P9U!$#Q0Q9VQ69!%51O!tV&!uA%1KQ9!$Tt,!s6$Z!#HN$3!#55-f0fj!+Sc$=H!#4hp!tW,:s!tW1!#J1$]O2S=I!ta&!%4W+:u!sS/!${E<!%3mL:v!#J6?^O2S=J!#J98!z,%_O2S=KO2S=L!#JC%S=M!#JFT=K!#JF,=N!#JF,S=O!#JIA9P!#JIM!t&$!#JI+S=P!#JL,!+4z<!#G'$!#6t+^!#Fr3^O!#Fr%=Q!#6{;^!#6{$^!#6{K^f^!#6{%^!#6{2OO4S=RQ=Q!#6{/=KO1S=SQ2Zfa!$@O3=K!yz&n!#4c$!#7'-T!#7'CSQ24!t-$!#7'I=!xD%7Q11!tH$!#7'$a!#7''a!#7'Ea!tz'!#7''a!#7''ZO4S=UQ=TQ29fb!#7'-b!y\%V!#7'/!#5j$W!#6y0!+B2'Q=CQ=B!#6n-B!#5S/C!#5S,!&yk0cO2S=YO2S=ZQ!#6n'dO2S=[!#6n/d!ss,Gfd!#6d,d!t70G!t7-!&yd&eO2S=!&m~?9WQ9[f0fk!%BH2!#4Zl:uQ9>!%Al4!&gS,S=^O2S=!$du$!#XdbQ1Kf`!t&/`O2S=a!zs-!#XyD!%AZ'_O2S=b!#4u>!t+$!x9$d!#4u'e!#4uUc!#4u-fO!#X=6!%AYF!sa$!#Ww7!#4QL_!#4Q,<z!#4J%g!#4J;_!#4J$_!#4JK_f_!#4J%_!#4J2PO4S=hQ=g!#4J0cO1S=iQ2Z!}X$!#4J1c!#4J'b!#4J2j!#4JCiQ24!t-$!#4JJc!wq$!#4J$c!#4J&b!#4J'b!#4JEb!tz'!#4J'!#3~%kO<O<f[O4S=lQ=jQ29fc!#4M-c!sM%m!#4M0YO2S=n!#4M0Y!~v,ZQ=Y!#4M-Y!#3</Z!#3<,o!#4M/dO2S=pO2S=!}n$!#4M$eO2S=r!#4M/e!ss,]fe!#4M,e!t70]!t7-s!#4M%fO2S=tQ!#4M>oQ9qf0fl!%>T2!#B%m?Q1AQ!#40$uQ=N!%>A1!#3E$!$&k$!#4If!#47/S=w!#4FO!s+0!#fA6=w!#f1D`!#f1:=>!sY%!#f-3!%=e7!s`0w!#B#/!%=\/!#3~BfaQ=`f_Q=d!#4z3vO2S=x!{[%y!u^1a!u^/S=zQ!'>w'1>Q=vO1S={fb!#312!sw$|!}$'!'?&C={Q=|!~wKvQ=v!~w'vO2O<!~F,=k!'?&-`!#6]-{!#6]%}!#6];`!#6]$!$[CKf`f!#nr%f`!#6]2QO4S=~Q=}!#6]0>O1S>0Q2Zfc!#6],=!%L+$n!#42$!#6U,>1!vWC>0Q24!s~$!v\K>Q=>!v\'>!#6U&c!#6U'c!#6UEc!tz'!#6U'c!#Cy'\O4S>2Q>1Q29fd!#6R-d!yu$>3!#S~4Q1Kfd!#?/,>4O2S>5!#d61!s7$!y{/>5O2S>6Q>5!#6t,>5!#5c->6!#d67Q1Kfe!t?/!'[9%1!#Ud/fO2S>8!tT38!tT38O2S>9Q>8!tT/8!tT09!tT8fg!tD0fh!#e^1h!t81fhO2S>:f!%B&,f!%B%/>!%s'3iO!'Qy>!&J26!s%'!%791!$\+-8?!$\$$_O2!sM4n!$\j3o!$^4+]Q2V!$\e$S>;!sf8!$^C%iO2S><Q>;!t5;o!s/&8>!sy&!&Sh1!$]s&!$]L6dQ11f4O2f2!$\:+!$\~75!$\~$!sJ+3!$\j-!$\eCl!$PLN31!$RmGs!us$uQ:SO3S>=!$U]+!#iXV>=!%991!$Qx88O6!$VhG!ufP!t::9!$S4Cv!u~0!#\X$:S!%jc$3S>>!v1b>!v11<!uqH8C!$X9e9T!tC'!$V~o:!vpC:SQ2rQ!$cf'!tN/!wOF!s]+!$VrU!s+$c!s+$d!s+$!#onH!#4P+>Q1Cf5!#5R$f4Q1?f3f2O2S>?!#7/-?Q1EO2!'t@$!sZ&!&3o%f1Q1?f4Q:UO2S>@!s[/@!#6U,f1!#6T+<7!s:&7Q1Kf!%'1,O3Q1Cf<Q1Ff6!'mV&!sO$5f6!$T`E!$TNB!#qv9DQ1EfoO!%-7&!#:y'o!#Fi1!u&+EO3!sR/foO2O2f7!s1$Q1nfqO1f9f8f:f<f=fiO>!#I~,P!#Ix3ai3B3z!$Q}$3!sK%z!s+$!'Q%P!#A]$!#>r/!#>c1=pO2S>A!#N70p!#;>'=qQ=p!#N7-p!#L~/q!#L~+>B!#<n/e!s;%!#kK,fO2S>!#kK0f!sp,tff!#<j,f!t40t!t4-E!#<m%gO2S>!$jx$!#<p$@Q;4!%#n%DQ1EQ;4!s1+1NO2S>!,4z'JQ;8!$\X%!yB/!%WG2;!&1I/;;!%WD:nO!%0V->H!$mI$>I!t+2!%6M-m!sY1J!%2E%!%6:&>HQ!%5{-!sy&O2Q>IO!%,U/!s@&Q!%5h:o!t61K!ti&L!{=%>L!s~&!sw'lQ!sI&Q!%5]:!'>E/S>M!sw&!w<&>!%@J$!%,o-!sI&!%5Z8q!st1O!st&PQ1!%-#/!s?&!%5]8r!sj1!%\C%>RQ>!%-7+5{g01h4S>SQ!sG+TeQ>T!%2:+sO2S>U!%/7%!%2:&;IQ!%20/I!$b~&1J!s3,!wV/!%2|'!%2,,;K!w4%;K!z20Q:l!%2\+!%1p,!%2G$DQ;M!vj4!%2G'!%1[,!%1o&!vP1!%2,31J!%1e';P!v6-Q>S!s?'S>VeQ>VQ;=Q;@Q;AQ;BQ;CQ;DQ;EQ;FQ;GQ;H!sY&!%6B&>WeQ>Wf4Q;UO1Q1yf;Q;RO1!zK4Lp!%,g$S>!%Nb%>Y!zA&Y!v3&S>ZfBQ;X!sc6!sf'BO2S>!%F},!x7&\!sp&\!{3&f3Q2IQ2HfH!%qb$i3C1apB013CQ2HQ2KpB113CfIQ2OO1!%ah^!$vCWwQ2zQ9!$nR&S>]!$yC-!t69!%bxD!%b=Fr!%b=0!'`LP!s/$3!$kL+3S>^!$mB+6c!w{-Kf!}G0_!we&_!+k5$!#5i-!#yb0!$iN%GfY!yC%!$dg$!#;f/i3D2zhpB213!$i[$pp!$dB'33!tR/p+01!$bq->`!tU&`!,YI%e!sf$!$fm%!s+$~!sl$!$dH$!$dZ$!$f9%!s2$!$eB$!$ef%!tD,2!$eD$;!s+$>!s+$?p!$e25!%YA8i3!,3A&!$f#$!sC%!%e<NFQ!%Xz':w!%X[$>aQ:xQ:[Q:wQ:\!#>@?>AQ>BQ!#=:$>DQ>EQ!#<@$!%V>`xQ>a!#b]':y!yV$IQ:`O1!%Dw,!~v&Q1Kfc!#B0-S>b!#3$%c!#>3$1!y6$!%Ui'!sg':y!sE&Q!%Ui-b!sq/!#7s1>b!#7s/!t6&O2Q>c!#<C1b!#7k4!t~+!#Y5$d!tr&e!yl&e!#8%3!sI&!%Bs7Q>7O2S>f!sk&g!#<'%g!#<'4f!#8?4!ub+f!vU1h!#8V6!s<'!%T_7g!sg1i!sQ%>i!sg,gQ!s<'!sa2h!w-5!%GO$;6!w<21J!%L4&S>j!wG1j!wG'1J!s3,!wO0j!wO8;:!vW&!%YK%>k!wD4!sI&!wD3;<!s`&l!w9&l!#<R4<!w96JQ!#C%%S>m!w,8m!w,5>!#>I%>I!vn0I!vn/>L!vZ/!#Aa'!#D5'OQ!#D5'>P!vG&!#AB$!vG2O!#D54>R!v<&R!#Ck4Q!#Ck:>!&=[->n!uj&!%\J%>o!z_5n!#Cd7;!'jb,S>p!sJ%!vQ2p!#CZ7;J!s`/q!sJ%>q!va0!s<&!sZ,L!#>R1Q11!#@TA!%OE7~O!#392!#?a'@O2S>r!z}1r!z}/r!z}7r!z}+>Z!wD-X!zZ8>[!zZ&s!w4&s!w45[!zZ6!tq'CO2S>t!z\8t!z\5!s]+DO2S>!%_T%>u!w-0u!zi/!sW+EO!~O,;SQ;TQ;VQ;WQ;YQ;ZQ;[Q;\Q;]Q!%L>1!'?C3!s;%!$2Q%>v!%L>>!'?I$!s0+!%L>JK!s'$!#je$!t<&!#m]0{O4Q>v!%L>8LO2S>wO1S>x!%JR%!'?b4>wO!%L>,!'?e2>y!#muCxQ24Q>w!uKKQ>wQ>w!#m-%>wO!%L>+N!%L>-!'?kE!sM$!u--!#n%&!se'2O<O<p+01GO4Q>y!%LA%!'?w-!s6&O!%LA9OO2S>z!#lL2!'n+%!v_,zO2S>{Q>z!#[f-z!#UQ->{Q!#lL6p+01!$:T$1!%LA,QO!%LA3!'?t1!s9&S>|!s0%!tE+!s5$!tG0|!tG2p+01RO!%LAbQ!%L<4;qO!%Ka3><O3S>}!#lh2;o!#lT'!%K88p!wY%!sS%!%K2&;m!s/&>}Q:Q!se,!%Jf:!%I-D!%GrD!%E/E!$UO[<0!$UOG<0!%BoQ!%DID!%AoD!#Oy9<3!#OLD!#P\WsQ!#h6%u!$IV$!#Pg'!t>E!%B,D!%@|,!uN;6O!%@h3!#hv_!+Rl$f!s+$g!s+$h!s+$!%@1T<8Q<9!#AE'f7O2Q1Ff7!#=K&!%?A';!#=l'f<!%?t0Q<<Q<=!%>9+>~!#<-&?f8!sw%!#Rl&!#Ri+>~Q1CfCQ1Ff9f:!t9%>!sB%!s+V!%>ZsWO2Q!%>P:W!%>P%=f\fcfdfip+01O!#6#$!#QP$!#T;$j!s+$k!s2-l!s+$m!s+$n!s+$!%=x;!s+$!#Ru$!+Wo$!,^K$!#T1$!,ew$u!s+$v!s+$w!s+$x!s+$y!sJ-!#j&${!s+$!%<{/!s+$!#U,4!#jf$!%<g$!#U9@6!s+$!%;s$!#UE@<!s+$=!s+$!#UQ=!%;]&9R!%;]2<O1O9Q=f!%;[,9P!%;h09=Q1s!s[/!t0$A!s23!s+/!tB%3!+Ms&<k!%:?$!$pC;p!%;\1!{:%!$oy-q!%;a-!$o\/r!%;a09KQ!$b,-!+:[%!$ak'=!$|_$!s4'2!$`n,!s:'!&~B$S?!s7+4!$ah,g02`N!$a;+?0!&q1$Q=6Q=7Q!$_0$!$\E/!$\6'=?Q=AQ!$Zp$=DQ=FQ!$Yl@9WQ9[Q!$W\y:sQ1KQ=!+8v-!#X|'u!v{$!$<P]9O!%89&?1!$IWF=JQ!$Vn2!$V/-!$H;$!$U;/!&bCC!$S\$!$Pi/!$PZ'=WQ=XQ!$OQ$=[Q=\Q!$NWA!$A0%k!$A0~Q1AQ:t!#IC$<x!&Z7-!w]&=!w]ek!%$-_=z!$@S2=bQ!$Mw2!$@-Da!tN%!$@-6!xDD9|Q=^f^Q=L!$@/3uO2S?!'h5$?3Q?1!&VL2=!'FL/Q!$LH$!$IR/!$IC'=nQ=oQ!$H:$=rQ=sQ!$G@@:CQ!&KQ&lffO!+C`rEQ!&KF1?3O!&J</?!$o8$S?4O!&I<0!s[/=y!s[1=!%Ko$S?5!&Jq'=`!&Jq$?6Q?6Q!&Jl$?6O2S?7!&In&Q:OQ?2!&J^$?4Q1D!zU$!&J^4?5!sB$!$yi$f0Q!sy%!sn/P!w|'!wQo!#Bp+!#pWT!$wgC!#FW,!#JvY8AQ8D!sd-!&H4Q!&H--!ww$9p!#D+,1Cf3Q8KO2Q!&G`A?!$,0'lO2flQ1Af?ffO5!zuq!|t]@!#fo+!#a{$iO2Q!$%o-!#g$'i!#g$3!$&'2!$@f>!y@\>]!xn]!--30l!zHU:A!$6W/Q2}!%#4Y!uz/>^!yU%6b!#Wd%!#V}$_f3O3f5O!$~zG!#3M'!wh/m!#kj5EO!-%D&mO2Q1Afmf@fg!&Nv/!z>;!&NvT;Q=N!#FY->!#FDVn0112O01!%?G$f0!+_=$3Ai3F2b!#IL$FOBO!u2%!%[nA!sr9!sJ%!sl%i3G3sf!um$3G!s{%3G!s?%H3HN!tJ%!u\%!+[9;!t4:Y!tz1!t,,i3I2RD!s2$Ii3J1!t,$3Ji3K2Hn!u{$K!t#$O!+Yg$!+Ye'1012!,e,%!t/$[!s+$J!sR$!sX%L!s+$M!s+$!-+RAi3L2IH!t<$!s\%5f0O!%n1$5o").
Qed.

  (** From the entry (a1 not yet reduced to the byte). *)
  Lemma memchr_body :
    evt psegs POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrP.f_memchr) fc None m (seg_rom psegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_memchr ()) [] "#%QLp%1p%2p%3p%4p%5p%6p'2g005hg002YS10g0034S11g003PS12g003nS13g0011S14g001OS15Q!s%1g0024S16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<p,2a0O2S1=O2S1>Q10Q!t:$7<S1?Q1=g007YS1@g0089g000NS1AQ14Q18O1O1p,3bufO2S1BO1S1CO2g008YS1Dg0096S1E!t]$!tU&FQ1EQ!tG%GO2S1HO2S1I!tB$0Q11Q12Q13Q!tc%2O2S1J!sv$9TS1KQ1JQ!sW%LO2!sV+g00:0S1M!s^,1O2S1NQ!tG&5!t=$O1S1OO1S1PO2S1QO2S1RQ1KQ1QQ1PO!t8$SO2O2O2g02a0!sm%1g02b8Q1NO1g00^^S1TQ1AQ1<O1S1Ug02G_S1V!sR$g01;FS1W!v6$!wD&@;S1X!up+YO1S1ZO1S1[g00BKS1\Q1[!tt$X!s%7!s]&]O1S1^O1!s$%S1_O1S1`g00BnS1a!sh$`O2O3S1bO2S1cO2S1dQ1Ug00I3S1eQ1Uf0g00?8S1fQ1<g02HgS1gQ1N!s`$S1hO2S1iO3i201bpB0120g00H7S1jQ1UQ1iO2Q!sn$Q!sg$Q!sb$g02JVS1k!s7$c!vX%Q1iO3e!sR'd!s5%g00RES1lg02K<S1m!vL&0RmS1n!u5$<Q1bO3O3S1og02KhS1p!sK$!sC$bO3O6!sy'oQ1iQ1UeO3g00:PS1qg00;]S1rg00<ep,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fc!|2$!td$!zW$!{Z%p,1mOGS1sg00>6S1t!tO:t0p,2t1p,2t2!t^0!sy12a3p,2a4p,2a5p,2a6p,2a7!u-Y2t3p,2t4p,2t5p,2t6OOp,1F!x2'E!#30,X!s+'X!s84!s5%Z!z9%u!zD,v!s/'w!s,%x!sA'O2S1y!vQ$g00@`S1zQ1UO1S1{p,1mg00ABS1|Q1rO1Q1\!|<$:O1S1}!{o-5!tL1X!t^1!|52!s>+_!tQ+1S1~!s3,!s9&20!s951Q1aQ1}Q21!|P$22g00CaS23Q1m!tl'!t'%!}C%24O1S25!ty&24!s;%6Q1aQ!s<%!t3$2O3Q1\Q25Q!sA/!ta$!sA$bO4S27!s:$7O1S28g00E9S29g00F;S2:Q1UQ!s+@g00Fh!vv%2;g00GUS2<Q1U!xV%2Q2;O4S2=Q!s;'a5!s;&!s8+t2O2S2>!s{';!s?+s7!sf+?O4S2@!s@+gpO2S2A!t\1!s_-3!s_+B!s;%!#3@$!sO33s11!sP+CO4!tc-raO2S2D!ul7!t6,a7!uB3s1!t562s9!sN&O4S2E!uo,0O2S2F!u<<!vH'S2G!tA,3!t/7t4!sQ+H!t4%IO4Q1{!x%=!u;-6!u;4!tf$J!t`68!t5+KO4S2L!tO,!wW$M!uA<!tn,N!tG,2!uA8!x&,OO4S2PO4S2Q!sp,!t7$R!uIAs2!sj+S!t=,0!xp90!sR+TO4S2U!tX,1O2S2V!t3<!{D,W!t3,4!uJ8!x8,XO4!wg%YO4!#5Z7XQ!#4o/2Zp,2fcQ!#4b$Q!#4]%O7Q1jg00HQS2[Q1AQ1}O1S2\O1S2]Q2<Q2\Q2!|e$^!#;w$2]g00IMS2_Q1rQ1yO2Q2^O3d!sm%JOS2`g00JoS2!{^$b!sZ$`g00KOS2cQ22O1Q2a!sW%Q2[g00LOg00LoS2dg0000S2eO2S2fO1S2g!tP$fg00M[S2hQ2dQ2eQ27Q28O4O2S2!#=\%2gg00N;S2j!t/&iO3dg00NlS2kQ1U!#3d$P6S2lg00Q>S2mQ29!xi7@Q!~k,!~P&f!{'$nQ!~6'DQ!{z+!wA'!vz;O2i211tpB0121!#>$$f0O5Q1TQ2eQ1MQ1NQ1DQ!#Dn%8O1S2oO2S2!zY$q!sJ$e!s+$Qf0O3i221z!sr$2!v[$eQ2qO2!#@H&0?^S2rQ2p!sr$6O1!#C}%[CS2sQ1NQ2og00bOQ1BO1S2t!#En&CO2S2ug00c4S2v!t`$PO2S2w!sG'NO2!s1'PO2Q1RpB1000!s+%S2xg00ce!u:$GO2S2yQ1K!sS$FO2S2z!sa'GO2!s?'HO2S2{!sf'|!s/'}!sQ'!s_$~g00dMS30g00di!t,%f1O3pB0000i232Ha!v&$3S31Q2~Q3!#H8'HO2S32!tt+!sI$3f1!z`%eMS34g00f3S35!t='O2Q2zeS36O1S37Q2|g00kHS38g00g4S39O1g00khS3:Q!s3&mDS3;Q2e!s3%bS3<!s3&126S3=g00ndS3>!sH'oOS3?g00onS3@Q3@g010NS3Ag012ZS3BQ2eg0152S3C!x_$2O2S3Dg0165S3EQ!s<%2oO2O4g015US3FO7g017?Q!t3&Q3AO2S3Gg017af0f!y:%`g00^>S3H!|7&`g018Sf0f2O2Q3H!|5$19?!tB%f1O3O4S3Ii244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!w?&!zz$3Jf0i277__arith!sG$7i287__sat13!s7$8i29!s7&2!s7$9!s=':!s=&4!s7$:i2;4cstr!s4$;!#G\&!{x$Q1hO3g00_YS3K!s9&2eg00]=S3LQ1rQ1s!~CM!#6<$f0O!w?$M!~KX3!}R'T!sw$Vp,2a0Q1WQ1[Q!#M,+]O1S3NQ!#LT$3NO2O3S3OO2S3PO2S3Q!sb$!#LO$!#Ka,=!sQ$S3RO2S3S!t9&0Q!#L;$3S!#L;5=Q!#L6$3P!#L6%3S!#L6+3Q!s5'lQ!#L+$0Q!#L#'3OO3O3S3TQ!#Kz$0!tx$O!#Kz,3TQ3S!#Kz$Q1q!w2'!w/NQ1QO2S3UO2!w0$S3VO4S3W!w6N!vp$!#H-@!#H41!#H@45!wT&X!#Gc'3Y!#Gv33Z!s95[!#H1%3[!x,%\Q!#H+'!#Go'1YO1S3!t-$^!#GW+!st$!#Gr+!#=D$24O1S3_O1S3`!sQ-Y!sQ&3OO4S3aQ28!{63!vP&!s8%EQ!#D0+!#Cm%!y0%!#CP%3bO4S3c!vz'S3d!#MQ:!v<%wO1S3eO1S3f!ur+2S3g!#?,;Q!#>p'3\O2S3h!#>p&Q!#>k$2ZO2Q3hO3dQ!#>V&Q2cQ3\!#>Q/!#>2%Q!#>,'!up$O4O2S3!#>,'Q2j!s^%3i!su$!#={%Q2lQ!#=q4!vD?n!v<&!z22!u\;O2!#=b%!{h$!#=b&1Ug02M2S3jg00ZeS3k!#Ek&!~&3g02N:S3lg02NWS3mQ12Q1JO2S3n!v|%o!~9'S3p!#3O&!wg%2O2S3q!sx+Q3jf0!t5'!s],!sZ03lQ3m!#\0$Q3qO2S3r!t<$!t9%sQ!t1%2eQ12!#?R%!sa1f0!sU+!t1,2!#3{&oO2Q3rg00`5S3t!#]J$aH!sr$tQ2uQ2wQ2xQ2yQ2}Q31Q33Q37Q2|Q38Q39O1Q!#<:%Q!#<5%Q!#<0+0nS3u!#:v+?Q3@!s%$AQ3=!s=9B!y?$DQ3EQ3DO4Q3FO7S3v!sVCg013hS3wg014O!s9$!#<l$FO2Q1<O3S3x!ss&O7Q3GQ3I!#;X$!#;L$!#;C&!#?_'!wi$yQ2{O2f0!#;@$!#:v$!#;&-!#:w$!#:o%2O2!#6S+s!w'$eQ3jQ3q!xI&g02OW!s5,O6Q3kg01;nS3zO6Q1lg02PbS3{Q!z3'3S3|g02QN!s8+!t1-|Q3o!#7^2!~f&!{Y9!#6e<!s22X!s>4!s%%!#YU%S3}!#6E4!#Wv440!#6X%40O2O3S41g02RXQ3{!#6/+3XO1!#5|,~!#6O02!sA-}!#6j3ZO1S4!sI'42O2O3O4S43!#6Z/!#5z%!#3&$QQ!#P2+UQ!#O'+!#Nh%!{m%2XO4S44O4S45O4S46O4S47!#NT9!#6M+S48O2S49!#6PE41O2S4:!#6P13gO2Q4:!#6P241!#6P@!uf$O4O2S4;!#6P-!s^$4;!#6P>!v:KnQ!#QW&!#6P%!u\;!#6P+|Q3o!#6P$!zX'!va&!sa9!zX:5!s5F!s;+;!wN'<O1S4=!zM3!s$3S4>!z]'>!z]%?g00WPS4@g00X<S4A!z&&!#>1-!s~$!z`91:!sA%S4B!#`$%3]O1S4C!yG,!#@'&S4DQ1aQ4CQ4D!sY%EO4S4F!zx&!vI&2`!#RI$XnS4GQ1<Q3SQ3qO3S4H!#Uv6!#AF1v!t7%I!ul3JO2S4K!#e;83eO1S4L!sS,MO2S4Nn010!s#$20000S4O!{JG?O2S4P!{J249O2Q4P!{J4?!{JBF!{J+Q!{J0?O1Q4Q!#Uv$Y[S4R!{L0!vf%f0!#T~<<1y!zp$<S4S!w6%Q!w1,kO3g00[JS4TQ1<Q49Q1nQ4C!s2$EO3O3Q!s?,!vl$2!~`$UO3!vO-101Q4Og00[oS4VQ4HQ48Q4JQ4MQ28!xp$E!#UV%!w`%W!s4'MO2O9O4Q4H!tg$jQ2`f0O2S4X!vV&4Hf0O3S4Y!s3$YQ!#M>-!yX/f1Q4KQ!x43!#Le:i2=3KalpB112=f1!t:+Q3HO3!tj&12!wK&eQ12Q3rO3S4ZdS4[Q4Z!#?k%3r!#?k%2`g00_<S4\!#@J&SO2S4]!uB%^!s}$!#?q$f1Q12f0!#O|%`Q4\Q4]!#<v$4_!tM%!#P&$4]!t&+Q4\f0!sJ&`!sr/0Q3RQ3tQ3Rg02SD!#N2$!#@Z`Q!#@U]C!s2$NO2S4a!#?k%!s^A4aQ3wQ!#@@O3N!#Z4$3NQ1HO2!#@EK3O2S4b!w=/3R!vq&c!w=%2!xY%0!w:,1!x,%d!y+&eQ2ef2f1O3S4e!#[I%4f!s>&1!ze%g!sd,2f1O2S4h!sd$S4i!sX%Q4i!sX&3f2O3S4j!s>%g019^!t@%f1n20!{,'1!{-$000i2>1m!xf$>i2?1n!s1$?S4k!u/&4f!{4$>!s+$?S4l!y4%!#Xq$S4m!{1&!ul%3S4ng02c>S4o!|^44K!|E9S4pQ29Q!#v]Q!#7&&?Q1=!w7&qO2S4rQ3!#I0&2rQ1J!sB&sO2S4tQ3SQ3op!#w#~!u]>u!#KY$!#VG%U!vX$mQ!ut%!#?:5!s+%LQ!#lq+!#lV%Q4tO2Q2OO4S4vO4Q!#l%2SQ2nQ2TO4Q2VQ!#Bj$w!#?d+K!#ZR?0!#Lv&J!#3,&!tpR3M!th&x!th%45!tIK2!v=,2!v=[n!tK&y!tKS0Q1j!t=%O2!yq'JO2S4zg02dBS4{!#J`$1O6Q4sg02eUQ1JO1S4|O6Q4rg02f6S4}!xK$!sL$!u5+4uO3eS4~g02TPS50Q12!{<$!zK8!#6d@p-0!s%+!}+$!#6s0g00lfS51Q2ef1O2S52!#PY+0n@S53!#638!#7A7g011RS54!sB7f3O6!#7x:!sX:4O6S55!#8U;!#8lZg013ES56!zl$6O2S57!#RS&58!tZ;5O6S59O7!sF;6O6S5:O7O7O7S5;Q1zQ3@!#:b=vQ58O7O8!#9]:i2@4__x1!z$$@i2A4__p!s4%Ai2B4__p!#Ir$Bi2C4__p!zR%Ci2D4__p4!s4$DS5<!xn310f1Q10f2!$5w-f0O2f3O2f4!$1,&0Q3y!sB&!y,$=O!#m&-@!s+$A!s+$B!s+$C!s+$DS5>f0Q1SQ1LQ1IQ1>Q1JfCO6!#;_Fg02gCS5?g02UgS5@!#A$&!#@T$oO2!#8}$5A!#:w%3nQ2aO3S5BO2g02V@S5Cp-0Q5@g02W:S5DQ5AQ5Bf0!sp'2Q1JO3S5EQ5Eg01Me!sU$EO2S5FO9i2E5lemm!#p$$ES5Gg02WkQ3nO1S5HQ5@Q5B!v2$!#8p%5IO2Q!tB'Q5DQ5BQ5If0Q!t/$Q5FO9!sq'Jg02YI!#]G'5K!}kM!w~&2eg00fTS5LQ39g00g`S5Mg00hLS5N!#og$kIS5O!s1%l2!s-&S!#t|%S5Pg00i5S5!#lW%i^S5Rg00j=S5S!#Mz%!sB$Q5SO2S5TO3g00j\S5UO2S5VQ!tG$Q5V!#3H&O3O3!#3L-HS5W!|r$!#CL$f1Q!s6%!#3b$!vN$Xf2!sE'O4O4!#Co'!#3kO!#D-F!~;%24O2S5Y!#D-&55O7!}N+!tAQ59!s@<:!#4NQ!#3i<7O6S5Z!#3i<8O6!#3f$!u;'g02Yi!vAU57!#`x/!#`uESHS5[Q!#5},\O7S5]O8!#4n<!#4f&F4__x!#4X$F!#4l$!#4d$!#4\$!#4T$i2G4__p5!s4$G!{b8Q10Q5=f!#4I$f4Q10f5!#4o%5=f6O2f7!#4h%5@Q11f2!#MJ0f2O3S5^O2S5_!#|o-!#4{,F!#5%:!s+$G!#5+2KQ1!#Im$S5`!s1$JfBfCO9!#5?F!$#B%ZMQ5E!tq'MQ4q!#xR$5a!#5>%bg02ZgQ!#GP%MQ1=!sG&cQ2sQ1=!#Z\&!$9?$5d!#N+b!#MmJ5dO2!yR+!#M;:1Q12!sP$!#M'K4S5!$'8&5cQ3RO3S5f!#Q8%5cQ!#E1%e!#Q5$3S5gQ5b!#S<$!#D9&!sb'!sF%h!#Em&=!sb+Q1Mf0!vc$!sJ&i!sa%f0Q4qg00VoQ1=O1S5jO!{#%=Q3Rf0O6i2H1H!tx$Hf0O1O3O;!#:r%=!s<%!s2-!s8+!sf$!#NB%HQ2aO3Q!#T`9Q4^!sF$!t\&!#TF2_!sc%!#T;5`!s]/0Q3RQ!#Pg-c!s^%!#P\2d!s=$g01[WS5kQ4eO1!#PQ%5lQ5kQ4gO!#W,'h!#<Q%m!#PA%5m!sH$j!sY'g01\0!#P:>!tj$<i2I1x!s1$IS5n!t`&5!#XC$<!s+$IS5oQ4!t+%nO1!#cM4N!#cM\!#`7-!s%'4<O1S5pO1!s$AS5q!#c;%5qO!yI$rQ4@Q!#c1'4!#bn,!st$2O3Q!#bn$!#bf/]!su's!#bf%5s!su%tO4S5u!#bf5!#^V$!#LH$3qO3S5vQ!#a}5XQ!#au,5wO2S5x!#au15y!#auE5rO2S5z!#au2NO2Q5z!#au25r!#au@!uG$O4O2S5{!#au-!s^$5{O3dQ4RQ!#a80!u`&k!#`t+N!#a5+5t!#a5-NQ!#a&55yQ4VQ5vQ4MQ4JQ5w!#`}%5tQ!#`r'5w!#`r%5v!{D$!#`h&5vf0O3S5|!s3$|!#`hA!w#3!#`h<J2K!#9Y$J!#`g'5v!#Za$!~h<\Q1Jf0O2S5}!#`:@!#E\'~!sx&kQ4lf0!s>%f1O3S6!#Fw'!sQ$3S61Q!#Y['4pQ4uQ4~Q!#Pl_Q5<Q!#Ii6J!#IiHQ5?Q5GQ5HQ5JQ!#G;NQ!#R$4Q!#Qq+!#Cd;!#AMA5[!#{G,62!#D[B!#OM,!#ACF!#A5:!uN35g!#N^&f3!#@r+4O2f5!#@r$S63Q!#@V;!#@P5!we56fJO7!wgG!$=4$!w\:2v!#@C&!#>-%4qO2Q3J!#><&a!#PB,000f2Q36O1!#LM8!x;U!wfOg01m1S6!#G~7Q5\Q5ZO7!x/^B!#F695gQ63g01cIS65Q5^f7!v01!w}A!#EO'5b!x-37fKO8!x--:!x-5i2K!$=d%!u:%K!x?&!#@G&J!s+$H!s21012J!#4W+!#@A?5}!#@A=5~!sc%5nQ5oQ60Q5kQ61!#=m55x!$%nP!#=s-!$%e4!#vR$_O1O1S66!#=b367!s958!#=u%68O2O3S69Q23g00DMS6:!$%1,^!$%l-!sn$!#z2+!$9,-!tD$!sA&!$?Y%6!sa%!s4,!t7%;O4S6<!$9M5!s+6=!$=T0?!#Is&!$K-%S6=!$QO%Q2>Q2?O4Q2AQ3V!$Ay$3bO4S6>Q1{Q46O4S6?!$&97!#AR-!#zb%S6@!vI+2S6A!#?,E69O2S6B!#?,15xO2Q6B!#?,269!#?,@!v=$O4O2S6C!#?,-!s^$6C!$9rD!vi9n!vI@!vF'!vC$!uj;!$&V'1lQ6:p!$CH06;O3S6DO3Q6=g00T6S6E!sI&[!sC$!$:V+1:>S6FQ3k!$F#%6;O2S6GO!$:Z4!x^,S6!#>T&0S6I!$9i%!$::-6Ff0Q!sk$!sP,!$:l0?Q12!sH$O2Q6I!$9I%6H!#i=+?Q3r!sG&S6Jg00U@!sY+!$4}&6J!t-$!$:X&6FQ3q!tE,eQ3kQ!$5|%Q6:Q3kQ6DO3S6KQ6E!ug$!v&&!su+KQ6H!$5t2!zj&!wM9!#3+B!~u11O!~U/L!~h5M!~h'M!}W%NQ23Q!~c09!~c0L!#Id+!~'%O!~'0!}$%!zF<!$\D%!w<%!zN%JQ2KO4S6PQ2MQ2P!#nM+S6Q!$\T;!}Y1R!#sN96S!}\1NO2S6T!}\26AO2Q6T!}\4N!}\BO!}\+U!}\0NO1Q6U!}\?!vBEn!v:0!v73!}\'R!}\B!yr$f0O5!#F}+6S!#y7V!#xy$!#xc&!|<,4q!#760VQ6H!#xwv!xO=W!#xw7!u\%!#5iD!zI%V!#9<CX!wv3!zk%!#yI&!#y&,!wZ<!#y&<!t{/!t8<x!xlM!#xq>!t:Hy!t:S0!#\a3!wIR!yg'f0!yf/!w]BQ1{Q!#3$'!v+Ej!td%O2Q4qQ5jO6Q4zQ!#zJ0Q!#z@%Q!#z;46SQ6WO3eg02hUg01]iS6Y!#zu$6Z!#PW47g01^IQ1eg01_4S6[Q6YQ4sO1S6\Q6Z!$-J&g01_SS6]Q12Q4sO2S6^Q!s4%1JO2S6_O3g01`0Q6[!vx&6[O1Q1!#s&%O1Q6[Q6[g01`!xP%eQ1@f1!sI$!#`?$!sZ%!$/B$g01a2!#]K$!v5&<!s+$IQ6\Q6^g01aUS6`Q2e!t>&2eQ6YQ2ef!#]e$IQ1@!s:$]!#v9%!s<%S6ag01b:S6b!vb$s!$8h&sO2O<Q6ZQ6_Q!s}C6aQ6bQ1J!s%$!$7c$JO2O<O<!#NE$g01bgS6c!v:'Q6!#i~$K!vK,d!ux&6_Q1JO3!#wt$5I!s<-2O3!#>:$_!s8$c!w='!ss0!s7$!sZ&^Q4s!sp'11!uQ$2!sD/!sx,^!uO$!#To;!um&!#a7%!#sX$MQ5N!s5$!#t+$R!s%-S!#=1$e!#:~&f!sQ'O!s+$P!sZ&6eO2S6gO3Q5TO3O3Q5UO2S6h!t04!s]'6fO3!s:&6g!s[1i!s[&!sd+6i!#uH-!#uL-!#u7&X!#uB13O2f4!s2&4O2!#uAF!#QQ9!#uXZwg016\!t`$YQ3DO3S6j!#rMG!#XS$!sS+O7!tQX6j!#sh062!#te-!uz~!uz0Q!#xI+!ujA!$+8$5!#H-'kQ5[!sc,!uzZ5Y!#vdM!tA%!sS+!vLG!#{cb1]!#q|+5:!t>-!y6Gk!tw'8!#Y+IFi2L4__x!#6m$Li2M4__x!$,|$M!s+$A!~|3!#4:-2r!#wx%S6l!#3~&f0Q6l!#4C,6l!#4C$5g!#48$!se,f3!sZ+2f3!sY,f3!#4u,!t/%3!$-|&!$-y$5O2f6!sH+3f4O3!#Z^1!#y;6L!s+$M!#Zv$f0Q!#xp'7f5f6f8fN!#Z[/K!#Za,Ki2N!#ZU%!#ZE$Ni2O3z!$qp%Oi2P3H!s3&Pi2Q3z!$qy%Qi2R3H!s3&R!s+$;O4!#`H:g01cc!$yc&Q5k!#;y&P!#gM%m!#r_%e!sJ$?g01dDQ1Pg01da!$zB'6nO2Q1Q!#<2$!#rj%e>!s|+!#:0%!sP$oQ1S!sJ,e!sJ0P!wJ&0!s4'QO!#b,$Q!s?$!#^o&g01fL!s_+6!$D2&6n!u%$!sJ+g2!sJ51QQ1N!sJ/Xg01h4!u?,peQ6pf4Q1jQ34Q!$z7%P!y\%oeO1Q1Sf1Q30Q2~f9f0f1O2i2S1!$2F$SQ2~Q32!x[$Sf:!#ci6Q!#cfVg01i@!#5~82O6!#hiM!$98<!#6AF7!#4A+!#iWmg01id!#yI%63Q!$8|%!}b$!xb-!#iRX@fT!#iR6i2T2z!${X$Ti2U2H!$#~$U!tK&6dO2ei2V2H!uO%Vi2W2H!|x%Wi2X2H!|j%Xi2Y2H1!s2$Y!sh%!s+$!#dw$!#oI:eQ!$$Y15kQ5gO1!s-$bO1!uB$!$$V&5kQ5hO1!#Jj/5kQ5iO!$=V$!$$=$Q!$$33!tV%f8O1O:O6OBi2Z3sfE!s=$ZOB!s-$!#ft;n0112001!#vL$f0O1!sJ-0!sd&!$${A!sj:=!sj'!sl&!tZ'ZQ1h!u-,!s;'i2[2R!s_%[i2\2A!s>%\o").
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
