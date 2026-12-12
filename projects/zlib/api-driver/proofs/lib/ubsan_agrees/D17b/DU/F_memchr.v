(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]







































 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_F_memchr () := KReplay.lz_vm "#$V<I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!tm>Z01C!uV@;bv_unsignedC;9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DU8F_memchr!s_&3NOB!svo7A_bound!u~<3ad!sC=6of_natC!v~19Datatypes6length!t'=pow!w+@2!wf>t!te=moduloC9!vFU3Lib8StepFast;sf_evt_stepC:!w;]5DUImg5psegs!sn_!x'+;!s,%_post!u\[5Frame3mkR!{0A7Z_to_bv!x3=sub!}=G1K!y=<option02!wx\PropExec7seg_romK!#4'C!}vBD!ul&_obligation_1K4ELinuxProcessSemantics5Riscv5Instr5instr08!sRHaluop01!um[6MState2MS!t<A7Prelude4tree02!sSO!w{E!sH3!#6\$2eq01I!sbC0I!sb;0C!ts:?!s<2>!u'$!sE+:fetch_word!tL<4bool!#9t-!sF82!tPZ8is_ecall!tN=prod00I!ydM!tz>!sr$1C!xAADecodeC:d!s-$_any!#5rc8sf_congTK!vEY>machine_result01I!snY=!sn'state!yN=!v$%3Sem5alu64C!{kIsex!#:}2!zc%8eq_trans!#4bc8alu_addi!sp[4StepD!#?T&_!#4h&add!u087f_equal!#7w;7add_0_r!#5EM5!sRG;branch_con!zqE!wG&6bv_eqb!zml1!y6E2w0!#8j@6!v{&!tbc<sf_!v1&pc!xk\Exec3evt!#4}A1!{+<ind_r!#=t<eqb!sa86!sa%!u-[7ZBridgeBinr64!#GR'_lit!syc6zr!sm$!uI24Znat5Nat2Z9is_nonnegC4!sK&9micromega9SatDivModCZ_mod!sP&!sW'!vG;>pow_po!t#'!#:x74True!#K;=:pow!sf9!x=,:comparison!sp>7!sL%e!y+=list02I!uv5:ZM!s1';!s|%!wJ$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!#@e<!sF%!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKin!#B==uni!t\?4kind!wX8!t|35!sJF3!sJF4K!ulL!te77EnvRing5PExpr!{BF3Op2!u38!sp27!sIE!zK>!w,$1!t[I3!t8E4!x^<8B!v<&!sH6!|S-CZ!sT$Checker_sound!sXA=!sX0!sR6!{C&4fi!#WH=6eqb_eq!#Bfc6v!#Bd$!#>:?9bv_!#Zt%!#Ns`6w0_lit!#?PEnd!sKEnot!#@gF!#Pxb6ret!#@:]!sl&;!sl%_fold!#Fr_@!#Fi&lit_self!wZd1!#?f^!y`+9b_addsext!#GiM4!tEW6Common6StrFun:!#[]%res!#C9+7Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=impl!#ORJ<MemImageType7Segment00!tp?@r!uS,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;'!#MyF5bvmapI!#RnHtree!wG7!u+3<eq!u[O8symmetry!t$IS!sT%ic!#j%n8res_none!#<AH1!#Np_8evt_d!t;$!#=v/!#^@&x!#E=3!s@,0!tH[!#fq$5munch!sja3ivl!tTbwmon!#ki[3Mem7mem_inv!sj_8bytes_at!wM83a!#WO$!sA7no!#n><7eqb_neq!z\o!#la&tai!#ZX<6to!#qF$!{#4;Zify!|P&;rew_iff_rev!#I<;3nat!#Pn=3max!t5B5mkrel!v\87iff_sym!#TQ=7inj_iff!t3Eapp!sK68ZifyInst@!#tR$_!v9%_eq!uJ<8max_spec!}09or!#Sv>div_mo!#vF=mu!w~=3di!#pn<=mod_pos!#wOA!sM$neg!sM25!v+%PreOmega1Z;div_0_r_ext!sL>mod!sL'!|&8!#Wq$!#5[[9LiaTuning9zify!#5a%!x44!#O027!wa85Fals!#:5/!{327nat_i!#KU7!yc/7!|#&!#8OC!#W:%4!#Ml=3Pol!#N|-!#z{5!#QqF6!#;$qadable!u~+5Lists4List9nth_error!#6O[Arr<!sl+_l!#jW3Peano2lt!t/_9u8ro_read!#8F^2wa!#4&=6inj_l!#aw>8inj_succ!#s'Y=ov!u:$_bytes!#nJIzex!#P>A:bv_extract!z8>N!#kC<!u,36BvBase@le!tx%_to_wor!wB`3zxb!sf_Azext!u]'!te$!#No[!#kP-load_goal!#NrM6!sRHmsiz!#6%]!tt+?sf_install!t|$I!#UHC4core00K!sOJ!#qJI9bvmap_set!uId7sf_refl!#7`;3fs!$2}<3s!#n>d5zr_bv!#_L;!#k4-2!sLH3!#A$79False_!#]^/N!#=W'Nat1N2le!uCc:zr_mod_any!#9-n5NOB_S!x[\!#_G-ndi!#@P;4lan!#_=bA!#sO-_wrap!$4LAbv!sL$!$0}M:!v#d!#~0$n!#~0\!vq/sltu!#E/<b2z!sC=ltb!#g>D3!zSd!tr%_b2z!w+N5!w+isltu!#7wM:!ucc;zr_lan!#zf$!}9n!#`i&mi!$'[83iff!#[a>Mtrans_co_eq_inv_impl!#a%=!#\t4ff_Tran!$<{$!uQoAb2z_word_zero_iff!zp<6ltb_g!#JGF9K!#O&:2!v^86eq_sym!xmc<zb!xm%maskK!#oc?!#yj/!#qVE5!v4<9add_assoc!$0TS2!#<J;4neg!$+#85proj1!#Ja'4Bool!s'$=negb_true!#Tg/!sG,>!sG$f!#;P$ff!w3c7zr!#Ec_!#>A'inr64!sl[4Exec6evt!#t2]!#:[%C!#o6&!$Oc-!#Vp;sub_0_r!tBb=!tB'plus0!#>ts0!#^Bvhead".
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
    ltac2:(KReplay.run1z (kr_t_F_memchr ()) [] "#&,Bp%1p%2p%3p%4p%5p%6p'2g0000S10g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16!s2%7O1S18O1S19O1S1:Q!s%1g002YS1;g0034S1<g003PS1=f6O2Q1<f6g003nS1>Q19p,2a2O2S1?O2O2g004XS1@f7O1g005hQ1;Q1<Q1=Q!sT+0O2S1AO2S1B!sD%g007<S1CQ1Ag007YS1Dg0089Q11Q12Q!u''Ep,3bufO2S1FO1S1G!t=$8Yg0096S1H!uk$!uc&IQ1HQ!uX%JO2S1KO2S1L!t=$!t^+?O2S1Mg009TS1NQ1?Q1KO2O2!sI+g00:0!u-,1O2S1OQ!t7&3!t,$O1S1PO1S1QO2S1RO2S1SQ1NQ1RQ1QO!v6$TO2!v8&:PS1Ug00;]S1Vg00<eS1Wp,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fc!w3$!u0$!wk$!v]%p,1mOGS1Xg00>6S1Y!tO7f8p,2t1p,2t2!t[,g00?8S1ZQ19Q!wt$f9!uY%[Q!s;&!uw$\!s4%g00?^S1]Q1?f9O2S1^O2S1_f7f6f5f4f3!uRY2t3p,2t4p,2t5p,2t6OOp,1F!tQ'H!{b+@;S1`!wr'`Q!s2&!s/+!s25!yR&aO1S1bO1!s$,S1c!s1,d!s@-2S1e!w1$g00@`S1fQ1:O1S1gp,1mg00ABS1hQ1V!{s$BKS1i!{7$!}5$j!tz$!tQ2!s//!sA/!s%%bO1S1k!tU%l!tm/m!tb-!s9&ng00BnS1oQ1jQ1nO2O3S1pg00CaS1qg00DMS1rQ!t`&!t7%!uw&sO1S1t!tm'!v,$uO1Q1oQ!s<&mO1O2O3!sc$!s8%!th$v!sI'v!t<%w!t+'!sD$x!}'$oQ!s/$!sG%yO4S1z!sg$5O1S1{g00E9S1|g00F;S1}Q1:Q!s+@g00Fh!w;&~g00GUS20Q1:!y/%2Q1~O4S21Q!s;$f5O2S2!s;%Q!sM+2O2S23!s{'~!s?+s7!sf+4!sV-gpO2S25!tY1!s\-3O!t//Q1\O2!sL43s11!sM&O4S26!t,-raO2S27!uf7!se&f!t01!}P$O2S28!t[69!u9+9!sV'f8O2S2:!u6<5!sY+;!u9'_O2S2<!sR5t4!sR+=O4O4O4Q1g!wv=!u6'!s\,>!tE,0O2S2?!t^68!sT+@!w|/!wL$A!u<<!t2,BQ!u18!vc'S2CO!xM/s!t#$D!u6>p,2s2!sd+E!vC'[!xV90!sP+F!u5/!wx$G!t-<!zy,H!vS&6O2S2I!u?6!wv,J!wJ%O4S2K!#5h5!#3Z&dO1S2L!#3/'2MO2S2Np,2fcQ!#4g$Q!#4b%O7g00H7S2Og00HQS2PQ11Q1jO1S2QO1S2RQ20Q2QQ1!vS$SO2g00I3S2TQ2Rg00IMS2UQ1VQ1eO2Q2SO3dQ!sr$JOS2Vg00JoS2WO2S2XQ2TQ!s9$KOS2YQ1pO1Q2W!sW%Q2Pg00LOg00LoS2ZQ1!yC$[O1S2\!tP$[g00M[S2]Q!sD$Q1zQ1{O4O2S2^O2!t&$\g00N;S2_!t&&^O3dg00NlS2`!vq$:g00P6S2ag00Q>S2bQ1|!{2=!s+$21Q2I!}A&3Q!#3+$5Q26O4S2cQ!}{22>Q28Q29O4S2d!xC&9O2S2e!sG'!|~&f!uT$fQ!|bK!~k'?Q!|0%!{{'2B!zY'!xu%]Q1?f:O2O2S2gO2S2hQ!{b'!{U1!{:,!#>$,!s_$O2Q!{,%!zx'!z]+7O2S2iQ!zB'S2jO4!zB$!yp;O2i201tpB0120g00RES2kQ1rQ1_g00RmS2lQ1x!tN$yO3S2mO3S2n!sD%SXS2o!tM$n!tr-^Q1=O2S2!zJ$qQ1_Q!sK6>!s/$_O2!#9z$2Q2qg00T6S2rQ1_!t@$yO3g00U@S2s!s{'O6g00VR!yq$!v5&O1S2tQ2pQ1^g00VoS2uQ1^O1O6O6O5Q1!{^%XQ!}A&!u}9Q1iQ!#>F53!s5:l!#=|2!#>-,2!#<k$jQ2!#<k$2wg00WPg00X<Q!#<x%t!#<p&t!#<p&2x!#=9&uO1S2y!tY$kO1S2zQ1oQ2yQ2z!sO%{O4S2|Q1{Q1|!uK+V!|E%XnS2}!vw%!w1'!wP$~O3S30!#4563!uR1c!u?-3!s1-2O2S33!sg4`Q!#4n,34O2S35n010!s#$20000S36!z59Q2OQ!#4e'2wO2S37!#3$%RQ!#4[$2NO2Q37O3dQ!#4F&Q2YQ2w!#4A/!#4#%Q!#3z'!v;$O!t[$8!#3z&Q2_!s^%38!#3u$Y[!zP$aQ!#3e4!#38-2dQ!~u0h!~k0!|j'f0!|i=11y!|i$1!wk%Q!wf'g00ZeS39!{J$[JS3:Q19Q2NQ2lQ2y!s2${O3O3Q!s?+!wC&{O2O3!w'-101Q36g00[oQ30Q2MQ32Q34Q1{!yL${Q2OQ10Q3!|r$!s1%4O2O9O4!sU$V!vc$Vf0!vI&V!tp&2gQ2~O3f0O3!s;$!sA-!#4u-<!}r%!sP&g00]=S3;!}%&!#7^Ge!#7^7Q!#BX;i!sV&!#7i$!#5L%<O2S3<!wo-!#6n3=O!{&$=O2S3>!#7yK:!#7y<3>!#7\N=!#7\@:O2!#7Y'!#7V&VQ1:f1Q33Q!|c3!z+:3i221KpB1122f1!wy<;!wy+S3?g00^>S3@O3!y3&1=!xw%!s1$!#7M%2~O2S3AO3S3BdS3CQ3Bg00^^S3D!yf$A!},$!#>v%_<S3E!#8-&!tE->O2S3F!wL%Gf0O2S3HQ3@O3i231z!|2$3f1Q1=f0O6!u3&!so+3=!#8w%S3I!s[$g00_YS3J!tN$G!tN+Q3Ef!u:%S3K!sO$!t#&0Q3Fg00`5!s-%aH!s-%bOQ1FO1S3L!#W2&GO2S3Mg00c4Q1OQ1QO2S3N!sD'OO2!s1'QO2Q1SpB1000!s+%S3Og00ceQ1IQ1JO2S3PQ1N!sS$IO2S3Q!sa'JO2!s?'KO2!sc'R!s/'S!sN'!s\$Tg00dMS3Ug00di!t&%f1!uO$000i242Ha!u[$4S3VQ3TQ3U!sf'KO2S3W!tq+!sI$Xf1!#D%$eMS3Yg00f3S3Z!t='O2Q3QeS3[O1S3\Q3Rp-0!s%+!y&$0g00fTg00g4S3]g00g`g00hLS3^!sC%i5S3_!s1&^S3`Q!s%$g00j=S3a!#8x$bO1O2Q!sX$Q!sS$Q3bO2!s1'aO2O3!xQ$j\O2g00kHS3cQ3]O1!s<$khS3d!s5$g00lH!t:%lfS3eQ10f2O2f1g00mDQ10O1O4S3fg00mbS3g!s8$g00n@S3hg00ndS3i!s;'oOS3jg00onS3kQ3kg010NS3lg010nS3mQ!sQ&Q3jQ!sG$Q!sB$1RS3n!sB7f4O6S3oQ!s`9Q!s[:5O6!sX<!soP6O6g0126S3p!u0:2ZS3q!v\$13ES3r!xN$4O2S3sg013hS3tg014O!sI%52S3u!sI$IO2Q19O3S3vO4g015US3wO7O7!tY;7O6O7!sG$1fQ3kO1Q3h!uXP!u88Q!u3$Q!tc&!~Q$xg0165S3yQ!uD&!#YA%2S3zO4Q3wO7!ssBzQ3yQ3s!sS&!u$/!tiWxQ3yg016\S3{!s7$sQ3zO3S3|!t\I|Q3tQ3v!t\+O8O8g017?!s[,lO2S3}g017af0f2!#=d$Q3@!#=e&g018Sf!{}$Q3@O3dg019?!vQ%f1O3O4S3~i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x2!s4$9i2:4__p!sB%:i2;4__p!sB%;i2<4__p!#7:$<i2=4__p4!s4$=!#3o4Q1;f2Q1;f3!#gT$f4Q1Nf0!#gB%f5!#<@%!#gJ&f2O2S40Q1<f2f1!sA0Q1]f2f3O2S41!#6y$41!sm&!#7f-pB1128!s+$9!s+$:!s+$;!s+$<!s+$=f0Q1TQ1MQ1LQ1BfDQ1?f;f=O8i2>7__arith!vC$>i2?7__sat19!s7$?i2@!s7&8!s7$@!s='A!s=%20!s7$Ai2B4cstr!s4$BO!uM$2!#;Y-3F!{U%43!x@$!vL+!#;I+1f0O2S44!sF%2TQ10!v3$3S45!#9\%46!s>&1f0O3S47!sd,!v]$S48!sd$S49!sX%Q49!sX&3f2O3S4:!s>%g019^!t@%f1n20!#@8&12!s-%0i2C1m!xS$Ci2D1n!s1$D!u+&46!vv$C!s+$Df0!#>k%@O2S4;!za&S4<!#?x%!s9$O3S4=Q3DQ1:g01:>S4>Q39g01;F!#PE%2S4?O2Q1:!s]$:f0Q2~O3i2E1b!tK$ES4@!sg%Q2~!sM+Q4>f0Q!s`$2~!#>w%E!sM&!#CQ+=!sH$O2Q4@Q2O!si%O2!sG,3A!sG&S4AQ2s!sW+6!t3'A!t+$e!tB+Q2~!tC,e!u@&nO6Q!#T4$39Q2mO3S4BQ2!s4$!#Rx%!sw,B!u;%eO3!#RK+!#FR;!#EM$!#e]&>O2S4C!#HOP3<!#HO6AO2S4!#G-&!#HO7BO2S4E!v8%F!#HO'S4G!#c1G=!#_C&4H!#H\74F!#H\%S4I!#H_GB!#H_@?O2S4JQ2JO4S4K!#He,33!#V>M!#V8-sO1S4LO!#V,24M!#V,%4MO!|e$NQ1qQ!#l~%tQ1HQ4LO1S4O!#V-%4OO2O3Q2!xt$4S4P!#U`%!u6%!vl/!v#>2~O2S4Q!us$S4RQ2GQ!u[0!#U>4!#Uc+O2S4S!#U&E4NO2S4T!#U&133O2Q4T!#U&24N!#U&@!u]$O4O2S4U!#U&-!s^$4U!s^$!#at%!#U'8!s+521Q4J!{aH4H!{S2!{1$V!sn'!{S7CO2S4WO2S4XO2S4Y!{V-Z!{VB!}F&S4[!{O9Y!{O+\!xN7f!{8;@O2S4]!{8&^!x[-!x<;O!#=L$0!#3h$f0O5!#5c%4>p,2raQ4!|3$_Q!#6?&g01=4S4`Q19f0g01=YS4aQ19g01>>S4bO2S4cO3g01>cS4d!#pr$1!#6h8H!#C?&4e!t-+Q!t%$Q4_Q!s}$f0!{p$!so9!#~l+raO2S4fQ!#P1$!sl+!t6$f0O2!ss%Q4eO2S4g!sw63!th%!uj%!tZ1f0Q!sY8!uC'!s>+!s^+f0!sS6!#9>$!s>,2!t+%!w+&g!vQ$?i!sD'6!vB&4fO2g01A4!s?-CQ4f!#Tq%uQ4f!s;$!ul4!sM&!#:f&!u72e!w34!sG44bg01BBO6!#]3$!tv%!#:D$hg01CH!vJ&!#:H2!sx%hQ4cO3S4i!v=0!#:]5!|9/!{S/!#4_%!{&&S4j!{,>!#7?3!$#Y1P!#774k!#77&k!#77$lg01DS!#f63Q!#|g14!#}//4!#}/&yO3S4m!#7K%!ty'!un'!#6EFlO2S4n!#6E14SO2Q4n!#6E3l!#6EAm!#6E'o!#6E/lO1Q4o!#6EZ]!#6EH[!#6E1CO2S4p!sn'!#6E6D!#>m$qO2S4r!#6B,s!#6BB!#8#$S4t!#6B8r!#6B'u!ym3!sK&HQ4D!#6&%vO4S4wO4S4xO4S4y!#fp@!#62&!{D-f0O5!{i$0g01E?Q1AQ1RQ1?!$5\%4S4zQ1=!~D$FLS4{Q2bp-!#KZ%!s2%i2F2mspB112F!w|$!sG,O1S4|g01GGS4}!s?%!sH%O1g01Gn!#Mk'g01HLS4~O4S50O4S51Q3;!|2%4{Q3dg01HjS52O1!tN5!tH%!#JX%53Q2TQ3dQ52!|?$54Q!tH'!sZ5Q4|Q51O4S55Q3;g01IiS56!sd'Q53!s{'7Q4}!s=-Q54Q55O4S58g01JVS59Q57Q!s4$KLS5:!sR05Q5:!tP<51!sD+Q50g01LCp-0Q4~g01M4O3!yk%O3Q3;O4Q1Vg01MeS5;!t0+1VO2O8Q1XQ5;!t401XO2!~5$y!~5H!#C++!z~-!z@/!z:&!#F,04zO2S5<O2S5=!#C7$5>Q2GQ!zV$5?O4S5@O4S5A!tRGS5BQ56g01NQQ1tQ1:O2S5CQ5C!tG$QQ2P!$19$5!#M3$PQ1EO1!wi'EQ5EQ2bi2G2ro!v{$GS5F!#N~$S5Gi2H2rv!s5$HS5Hi2I2fc!s5$IS5Ii2J2p!s5%JS5Ji2K1!sa%KS5Ki2L1R!s4$LS5LQ4}Q5CQ5KQ2Tg01O=!tb&MO1S5N!sD'JQ2TQ5CO1Q4!vU$5I!#9]$O1S5O!zP$QQ5H!{r$Q!sK%5DQ5G!s\$DO1S5P!s:$EQ5!|a$5EO1S5Q!s:&2bQ5Q!|V'O4S5RO4S5SO4S5TO4S5UO4S5VO4S5WO4S5XQ59Q5LQ5XQ5:Q5MQ5KQ5W!s2$!tx$5VQ5:!ts&5U!zM$!tk$5T!sJ$!tf$5S!s2$!t^$5R!s2&2b!~'-OjS5Y!t`&!s$03!zC%Q5AQ4{!su$MQ5Mi2M1r!vs$MS5ZQ!uf&M!s%$NQ5NO4S5[!zP+O2!sb$M!se$Z!xa'\Q!w7&DQ!si%5[O4S5]!s]%O1S5^Q56!s]$\!sZ'_!t6'!sc$5]O4S5`!v?$_Q5`!v?'\Q5]!us'ZQ5[!s>'!tk%YQ5M!u]%S5a!uX$5^O4S5bQ4sQ5;Q5M!u%$O8Q1g!s6$DQ1gO2S5cQ4xQ5@!u~'!u&&!|z+!u\,!tk&Q5^Q5bQ4u!s|'u!s|$2D!s|&2DO2Q4wQ5?!u^'DQ5Zi2N1!{P%NS5di2O1l!s4$OS5e!ut'd!ut,f!ut$eQ5f!u\'d!tI$aO4S5g!uS$Q4RQ5>!tk'd!tk-!tD%d!v|'hQ!su&!s/%!sd%O4Q2E!u8&2EO2Q4QQ5=Q56!z2$Di2P1a!to$PS5i!|>'DQ5OQ5PO4S5j!sx$iQ5j!zf'D!vW$Y!|9$!wF$20!x_$Q2~Q5<!t$$0Q1!#^_$3S5k!s{$!#Pj$T!#bx$5OO4S5l!t$$kQ5l!t$$!sH$5OQ5Y!st$!t$%tQ1=Q4zg01PY!#Hu&0!{X$Q!#l2$Q4z!#rv%O7O7Q2FQ2F!ud'FO2O>Q2GQ2G!wy'GO2Q4vQ4v!xB'vO2O=O;O;!$Gw$1!sc%Cp,1FO2!#E\,!s0,5;Q!#H`0!$HU&fcQ5;Q2Q!s1$O2Q1g!z@$cp,1mp,1m!t$$Ep,1mO2!#EZ+!s-&!sB$!#73'2OIO;i2Q5lemm!#qy$Qg01R3Q3LQ3MQ3NQ3OQ3PQ3SQ3VQ3XQ!#qH&!#^z%!#oz%Q!#os%Q3fQ!#oI%!#j~;!#h<?!#hq$zQ3sO3g01SHS5mQ3x!#hL%S5n!#l,Zo!tGBsQ3yQ!#kh'S5o!#k>-!s`B5m!s`,O8O8Q3}Q3~!#i?$!#i3$!#i&$!v~$8!s+$9!s+$:!vg,!z/$Q1]!#cL$!#bA$5p!#hI%<f1f2O2S5q!#{_&f2f3O3!#gZ'!#g`7f0!#hd%IO2Q1?fIf8fBO!t`%>!#fw$!#g'-!#fx$!#fp$!t3&CQ1?O3Q3JQ10f!#R0$@f0O!#jw$3f<Q1?f0O6i2R1H!s_$R!|A$So!$&[2!#M]:!#?,%!#Ua/!#>|Brg01U5S5sQ1!$<X$1UOS5t!s4%Q!s/~!s/7!#?w$!#in%!$=|I0Q1:fNO2S5u!$,NQ!s`$LO2S5v!#J{$5w!#L>1QO!$Dg&!#L;7R!#bP$S5xQ!$H4OMO2S5y!$,_<5x!$,_3!xI%!sH&!#[G&OO2S5z!$,=2!#F3F!$VX8>f=f<p!$VR'Q5<f;f:f9f8!$Up$p!$UlUf4f3f2f1!$U`%!tk4f0!$-n-Q1;g01UiS5{Q3cg01VmS5|O1p,1mf0!sF'WoS5}Q1V!s<1Y3S5~Q1Vf0O2g01Z7S60!s5$Q1A!#NW&!ww&61O2i2S2m'!}2$SO2i2T2t6!s4$TO2i2U2t5!s4$UO2i2V2t!#u'$VO2i2W2t!#[-$WO2i2X2a!#49$XO2i2Y2a!sl%YO2i2Z2a!sl%ZO2i2[2a!sl%[O2i2\2a!sl%\O2i2]3a2!t[%]O2i2^3a1!s5%^O2i2_2t!#Q=$_O2i2`2t!#3:$`O2i2a2t0!s4$afBQ!}}'!}o~!}ok!{g+!}ePKO2S6!#mO%63!}e2P!}eAQ!xl'4!}eB5w!}M864!}MC5u!}CmP!}C~!}CJ61!#XL%S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^O!{=+!{7%p,2t1!{+~!{+8!z{Wv!z{WJO2S65!z{&6!z{+5z!zt?P!zt'7!ztB63!zt97!ztDy!ztmO!x0$!zw~!zw~!zwWp,2t2!zo~!zo/!zfV!#6%%!zfRIO2S68!zf&9!zf,u!zf?O!zf':!zfC6!zf9:!zfDv!zfmNp!$pS5!zi~!zi~!ziCQ1\!z_~!zVZ5!zVWHO2S6;!zV&<!zV,y!zV?N!zV'=!zVC9!zV9=!zVC62!zVmM!zV:Q1\!zW~!zW~!zW6Q4X!zOx!zFW8!zFWGO2S6>!zF&?!zF,v!zF?M!zD%@O2S6A!zIC<!zI9A!zID5!zImL!zI=Q6@!zJ~!zJ~!zJ+!zBr!z9W;!z9WFO2S6B!z9&C!z9+6!#Lg?L!z9%DO2S6E!z9C?!z99E!z9D8!z9mK!z9?DQ6D!z:~!z:}f@!z1f!z$W>!z$WEO2S6F!z$&G!z$,5!z$?K!z$%HO2S6I!z$CC!z$9I!z$D;!z$mJ!z$?HQ6HfH!z$~!z$sf?!yx]!yoWB!yoWDO2S6!$1E%6K!yo,8!yo?J!yo%LO2S6M!yoCG!yo9M!yoD>!yomI!yo?LQ6LfGfF!yo~!yoif>!ygT!y^WF!y^Q4p!yT&N!yT,;!yT?I!yT%OO2S6P!yTCK!yT9P!yTDB!yTmH!yT?OQ6OfFfEfD!yT~!yT_f=!yLK!yCWJ!yCRV!yC&Q!yC,>!yC?H!yC%RO2S6S!yCCN!yC9S!yCDF!yCmG!yC?RQ6R!yA$CfB!yC~!yCUp,2t3!y>B!y5V!~z&!y5MD!y5&T!y5,B!y5?G!y5%UO2S6V!y5CQ!y59V!y5DJ!y5mF!y5?UQ6U!y3%fAp!%NsZ!y8rp,2t4!y09!y#WV!y#R!$L&$S6W!y#,F!y#?!%$P$6XO2S6Y!y#CT!y#9Y!y#C4p!y#mE!y#?XQ6X!x}%f@p!%Tt_!y&hp,2t5!xz0!xqWD!xqH4t!x`,J!x`?!$i&$6ZO2S6[!x`CW!x`9[!x`DV!x`mD!x`?ZQ6Z!x^%f?p!%ZVd!xc^p,2t6Q5s!xR35B!uR>C!uR>4qQ4q!uP%f>p!%]&p!uUMp,1mg01[<S6\!uH'r!uH>B!uH?XQ4X!uF%f=!uH~!uH$!yv1S6]O3Q1;Q5{Q3cQ!$0e&p,1mO3S6^!sA$!$0e&!s<'_!s<$~!s<&O2S6`Q60!s5&!$0g,S6aO2S6bO2S6cO!%$C$bQ6]O2Q6\Q6^Q6cp,2MU!s4$_Q6bp,2WM!s4$`Q6ap,2MIp,3BUF!|A'!s$AQ!%et~!%et<Q5rOHeO4O2OBi2b3sfEpB212bOB!s-%!s+$2!$=T$!s2-!s8+012!%B4&3?Q2WO3Q3CQ3BQ!%<#3Q3H!sF$!sZ$!%;N4I!sc&!%;64K!s]/0Q3FQ!%#S,43!s^%!%#H144!s=$g01[WS6dQ45!$U{'6eQ6dQ47O!%>~&48!sR$S6f!$Y'%6f!sH$:!sY'g01\0!$~~>!tj$1i2c1x!s1$c!t]&6epB1121!s+$cQ4<!s~$=O1g01\Qg01]iS6g!#7k%AO2S6hO1S6ifAf@!#8/%6hO2!$:f$f;g01^I!$Vp$_4S6jQ6iQ6i!%%u&g01_SS6kQ1=!s\$S6lQ6l!uz$`0Q6j!vp&6jO1Q1DQ!$Ls&6jQ6jg01`U!s9%Q1Df1!sI$f0O1!t'%6j!%&b$g01a2!v#%!wW&!$7^$c!tX$lg01aU!un$j!uw'gQ10f0!v3'!y%$!tp$f0!#4;%cg01b:Q6hQ6h!%B~%6hO2O<S6m!s|%Q6mO<!$K7$g01bgQ1=Q4EO2g01cIQ1;!%?N%4E!%C\'!uz%4EO2S6nQ4EO3!%08'4E!%D,-6nQ1=O3O2O2!s['WO2!z?$!$LH8Q!$LB6eQ10f1O2!$LI+!$J/E!%6~&!$J'@!wz&10f0f0O3!$I;$f0f!{4$!$Hv'A!$Hp-i2d!%0{%!sI%di2e3z!%1G%ei2f3H!s3&!%5b$BO4!$O4:g01cc!%DQ&Q6d!y7'Q!$KF$6o!|Q%10!sJ$Cg01dDQ1Qg01da!%E0'6pO2Q1R!yH%!|\&e>!s|+!%DS%!sP$qQ1T!sJ,e!sJ0!tB$2!x]'Q!sx$Q1<Q1R!%V^$2!s_+fL!u%,o!xW'p!u%$!sJ+g2!sJ51RQ1O!sJ/Xg01h!%GI+6reQ6rf4Q2OQ3YQ!%E$%Q!yS%qeO1Q1Tf1Q3UQ3Tf9f!y%$!x4$PQ3TQ3W!$X+$f:Q3[O1!yb&!$S%Vg01i@!yw85nO6!%?fwx!%>q/S6sQ!$R_0!sz96s!$S[Dt!$Ry,!$R{K!vX&5pg01i!$\e%Q!%;k'1O2Q5q!yB%40Q1N!%;_$O!%;O;f0Q1?fPf?fIO4!|e-!$R]%i2g2z!%;8$gi2h2H!%:c$!&#T+fK!zb$fKQ!&#~$ei2i2H!sp%ii2j2H3!s2$ji2k2H!#<$$ki2l2H!}X%l!sv%!s+$!#<R$!$Sy5f9O;!s0$!#<zAn0112E01!%Y,$!$T<$!sJ+EOBOBi2m2A!#=t$mi2n2HN!s`$ni2o2Hi!s2$oi2p3x1!w;%pi2q3x1!$I|$qi2r3x1!$I{$ri2s3x1!$Iz$si2t3x1!#8e$ti2u2x!sL%ui2v1!s~%vo").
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
    ltac2:(KReplay.run1z (kr_t_F_memchr ()) [] "#-YYp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g01_4S10g01jAQ10g0000S11g000NS12g0011S13g001OS14Q!s%1g0024S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<Q!s%'g00I3S1=!t>$1]iS1>g00?^S1?g003nS1@Q1;p,2a2O2S1Af4O2O1S1Bf5O3g002YS1Cg0034S1Dg003PS1Ef5O2g009TS1Ff5Q1AO!sc$Gg004XS1Hf6O1g01[WS1IQ1=Q!uZ$:0S1Jg007<S1KQ!tE+0O2S1Lf7!sx%6S1MQ!uN%NO2Q1EO3O1S1Og00]=S1Pg00;]S1Qg00<ep,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fc!th$p,2a1!v9$p,3bufp,1mOGS1Rg00E9S1Sg00>6S1T!tW7f7p,2t1p,2t2!tc,g00?8S1UQ1;Q1KQ1Lf8O2S1VO2Q!s;&J!v9,1O2S1WQ1M!xr':!xj%XO1S1YO2S1ZO2S1[!sa'?Q1Af8O2O2f6f5Q!t4,V!sj$5O1O2!t7,!s8'S1\f4!vKY2t3p,2t4p,2t5p,2t6OOp,1F!t1-!z{,@;S1]!s4$]!s%'4!s+'4!s8-!s2%!{M&^O1S1_O1!s$'S1`!s1,a!s,%b!s8,cO2S1d!x0$g00@`S1eQ1<O1S1!x'$g00ABS1gQ1QO1O7O3pB1000!s+5i203x17pB1120i213x14!s3$1i223x13!s3$2i232x5!s2$3i241i!s1$4S1hi251kpB0125Q11Q!}G-!{v$0Q1Bg00j=S1iO3Q1GQ!|C%Q!{P$5hS1jQ1CQ1DQ1EQ1LO2S1k!s7'KQ1Lg007YS1lg0089Q12Q13!|D&mO1S1n!zn%O2S1oO1S1p!|k$8Y!wX'!v{&q!s6$:O1S1rO2S1sO2S1t!t6$!tJ+AO2S1uQ1FQ1AQ1s!yW%!sD+!z>$v!sD$ZQ1Y!~e%w!s,%xO2S1yg01jbS1z!um'>!ze&9O2S1{O1S1|Q!uz%!#3,$1_SS1}!t'${!~_&S1~g01`0S20!si$1!sr%O1Q1l!s]%O1!s?$0g01`U!s9%Q1lf!s>$lf0O1!t-&0f1f0O3g01a2!s1$2O3i261y!wp$6i271x!s1$7S21Q1|!sn$}Q1Ef0O2!s?'2Q1{O1g01aUS23!sI$!tc%1!uT$1f0!sP%Q1lQ22g01b:S24Q1{Q1{g00H7S!y&&{O2O<Q1iQ1EQ!s9&EO2S26O<f4O4Q1~g00bOS27Q!x5$28!w='pO2S29g01bgS2:!s9$!vs$;O2S2;O2g01cIS2<!wp$F!t-$;O2!v7'}!s7'S2=Q2;O3!xA+2;!tQ$!sO&2=!#6~$!xa$}!t4,<!s8%1g00c4S2>Q1W!xj$S2?!to'WO2!s1'YO2Q1v!|k/S2@g00ceQ1qQ!z7$2A!tt&1qO2S2B!sa'rO2!s?'sO2S2C!sf'D!s/'E!sQ'!s_$Fg00dMS2Gg00di!t,%f1O3pB0!~2$82Ha!wb$8S2HQ2FQ2G!sf'!t-$I!tt+!sI$Jf1Q25g00eMS2Kg00f3S2L!t='O2Q2BeS2MO1S2NQ2Dp-0!s%%!x{'1g00fTS2Og00g4S2Pg00g`S2Qg00hLS2R!sI%i5S2S!sW$iO2S2TQ!s?&1kIS2U!s1%l!w6%1lSS2V!#7^&2WQ!s_$g00i^S2XQ2XQ1i!~9$2!wU$ZO3S2[!sK%!sC+2S2\O3O3g00j\S2]!~y$kHS2^Q2PO1!s?$khS2_!s5$g00lHS2`!sh$`!t;%mDS2a!}+$f2g00lfS2bQ11f3O2S2cO4f1Q!sF&O4g00mbS2d!s5$g00n@S2eg00ndS2f!s;'oOS2gg00onS2hQ2hg010NS2ig01m1S2jQ!sQ&Q2gQ!sG$Q!sB$0nS2k!sB:26S2l!sB;ZS2m!vn%52S2n!}0,og013hS2pg016\S2q!sL%3ES2r!sL$4!wB+sQ!s9&5O2S2tO3S2uO4g015US2vO7Q!tM9Q!tH$!sb'^O2S2wg01SHS2xQ2uO4Q2vO7O7Q!uP9!s|Bug0165S2yQ2o!sq&g011RS2z!s]7f5O6S2{!t>$1eQ2hO1Q2e!tFVwQ2x!tA,!srD!uQ:!tr96O6S2|!tOBtQ2pQ2s!tO&S2}!tT/!s~97O6S2~O8O8O8g017?!sL,iO2S30g017af0f2!~c%JOS31g00^>S32!#5z$31g018Sf0f2O2Q32O3dg019?!yg%f1O3O4S33i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#9t$=i2>4__x3!s4$>i2?4__p!sP%?i2@4__p!sP%@i2A4__p!sP%A!#4J4Q!#8l-1?!#;T$S34!#8L&f2Q34!#8i,34!|2$f!#8]%!sI$3Q1EO3Q1Cf6Q1Ff!sC&f8!#B4712<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q1PQ1QQ1RQ1SQ!#G|9A!#G|6!#Fi,LfBO2S35O2S36Q!#GB1BO2O2S37f@f?!sZ,35!#GE-S38Q1\f>!#G8r!#El$Q!#E_$Q!#EZ,!#9y$fB!vu+5!vu$f5!u$$f6f8f<O9i2B7__arith!y=$Bi2C7__sat20!s7$Ci2D!s7%19!s7$D!s='E!sN&1!s7$Ei2F3z18!s3$Fi2G3H!s3&Gi2H4cstr!s4$Hi2I3Hk!t'%Ii2J2AB!s2$Ji2K3Hal!yp$Ki2L2HN!s2$Li2M2Hi!s2$Mi2N2H!#G$$!sD%!#AL$!zj%!zb%!zZ%4Q10Q1h!zT$!#GL5Q2Xf6!#CG$!#GK,Q1jQ1yg01mUf9f3f2O3g01UOS39Q1n!s%$=g00HQS3:Q1nO1S3;g01njS3<Q!#GE&Q1>f:!#;8%GUS3=Q1n!{l%>O3i2O1b!to$OO2Q!s}-Q3;Q!sk2;!tn$3>O!uH%O!{-G:!{-D;O2S3?O2!{',2;O2f9f8!zy-?!#O@0\f7!zv~!zv1f0!v/<=!v/+g01oH!sB0>O1f1f0O5g020QS3@!s;&Q1oO2g020iQ1Q!t:%L!s\%f?f2g021o!v7&?O2O1S3Ap,3BUFf1Q1zQ!sm%?!sm&Q1F!#I-%!v^$pO2S3BQ!#J]'3@Q1lQ1Fg022nS3C!sa'22!s,%!#IKCQ24f?f?!#I+$!t^$<Q1oQ1p!#I>&!t@$DO<f0O4Q3BQ!#Ln4@O2S3EO1S3FQ2XfB!#Kj'!#Ho&3EO2!ug$lfBO1!xU-3S3GQ!#Ly>21Q3FQ22Q3E!uDKQ3EQ3!#KL&3E!uG$!td%!sZ$Kf0!tO,!sa%S3H!ti&!t2&!t_+!#EA$lQ1lQ3Hg023PS3IfB!u?'!v@&!sa%2O<O<f;O4Q3GQ27fCO1!#H`&lfCO1O2Q28Q29Q!#LT-CO2S3JO2!#:a/!s7$!v^0JO2S3KQ3J!#:d-J!#LO-3K!#LO8D!#LO%!tD%fE!t91fE!t81fEO2S3LfE!t6,fE!t50L!t52fFO2S3M!t0$?Q2@Q2AQ2EQ2HQ2JQ!#Jj&!sD$!#Hb$Q!#H[%Q!#H6$1O2S3NQ!#G{%!#BDR!#A~?oQ2yQ2t!#A~&3O!#At:3O6!#BA,3OO8Q30Q33!#@r$!#@f$!#@]$!yE$<!s+$?S3P!#?j&!#VA%!#6n$Qf1O!#P?%!uT%R!#>u3?S3Sf0Q1FfLQ1AO2fLfFO!t=%!#:5$E!#;5$!#;&&P!#;;%2!s7$Pi2Q3z!#;_%Qi2R3H!s3&R!#;N$!#;G&S5cstr!#;;$S!#;N$!#;G&T2H!s>%T!{&$<Q3AO2O;Q1=Q3:Q2_!#9^%TO1S3Ug0244S3V!#4z&3A!#N?'4Q3=Q3TQ2OQ1nf2Q2^!s`&W!y:$3g00^^S3XQ1<g01:>S3Y!#8f/@O2S3ZO2S3[g01;FS3\Q13Q1_O1S3]g00BKS3^Q3]Q1Eg00BnS3_!s4%!#3C$`O2S3aO2S3b!#<W%3:!#^c$3cQ3:Q3TQ3cQ!u1+f0!u011<g0259S3dQ1mQ1;g025dS3e!s1%6MS3fQ1mg026kS3gf0O1O4O3S3hO2S3iQ1fi2U2bsn10112700021112U00!t'%!ua'@Q1mf4!#Bo$jO2S3k!#<L&S3lQ!v<$!#;M,ZQ3a!|n$!sB&1Q3Z!y}$=Q!uK8!sa%!z;%m!uV/iQ1f!ti7kO3i2V1z!tQ$VQ3XQ3U!x603Q3WO3S3nO2Q3U!tG2f0!t$BW1o!t$$W!uP%g027kS3of3O1!wj'c!v>%!u&%pQ!v-,Q25!sD+!v\03O2!v^%q!#49$!sK+!t#%O2Q3qO3eQ!x8'Q!x3$Q!x-$Q3gQ3n!x&%g028k!sX$6!v`-3[!vV,f0O6!wN&1EO2g00VoS3rQ3Z!s[$!z|,@!t/$[O2!wv&S3sg00U@S3t!x3+6!w|=3s!wrG!uK$!sj=b!sjKg00[JS3u!u&%g00RmS3v!|Y$;Q3`O3S3wO3S3xg01CHQ3[Q3]!s>$!u9'g02:9!tF+x!tF'!ta$h!x'$US3yO5S3z!u+1zQ3qQ3ce!~k$:PS3{!#D~&!#D{8@!#D{CAO2S3|O2S3}!#M'2!sA$~O2S40f?f>!|d-|!#M-/41Q1\f=!#E6~!#E6'Q3^Q13Q19O1S42!tU$!#m6-!s%/]!sA4!#mo-!#i`$43O1S44!s2%!s9&6!#mL'47!s1'!s9,8Q3_Q42Q48O2O3S49g02;Gg02<3g00JoS4:!tr&!t&%!#oS']!#n|,4<O1S4=O1S4>!sv$!sL$!t=$!s{$?Q3^!s;'4O1S4@!sL&4@O2O3Q3`O5S4A!t%$6O1S4BQ1Sg00F;S4CQ1<Q!s+@g00Fh!#8#$4D!~X%!w?%2Q4DO4S4E!~m&41!s9&!sK,!x^$F!st'!sd,s7!sd+G!sV-gpO2S4H!tR1!s\-3!t/0Q1[O2!sL43s1!tV'O4S4I!t,-raO2S4J!u_7!se&f=!u93s1O2S4K!t[69!u9+L!sV'f@O2S4M!u6<5!sY+N!sW&?O2S4O!sQ5t4!sQ+PO4O4O4Q1f!wn=!s_&Q1\!u640!vB62s8!vA-Q!tD,!wF$R!u6<!tc,S!t?&4!t,8t!wo'S4T!u2$!sh+!t/$U!u9>p,2s2!sd+V!t5&3}!xX90!sP+W!z5/!wz$X!t-<!zy,Y!vV'n!#;8/0O2!#Kf%OS4Zf!|b$!z&72t!x@,\!wm%O4!#zW7]Q!#yU+O2S4]!#Rl8S4^Q25Q3:Q12Q42O1S4_O1S4`Q3=Q4_Q49O2S4a!#<v$4`g00IMS4bQ1QQ1dO2Q4aO3d!sh$1Q4:O2S4cQ!#b?%0KOS4dQ49O!sA$!sM&:g00LOS4eg00LoS4fQ1!tn$gO1S4h!tD$gg00M[S4iQ!sD$Q4AQ4BO4O2S4j!tW&hg00N;S4k!t,&jO3dg02<_!tg$!uS%!#:[$!#;K$}Q3wO3!#:f+yQ4[!#3p$P6S4lQ4eg02>0S4m!xk$;!#q]%4nO2Q4iQ4mQ4ng02>Yg02?BQ4;!w]$?f0!|0=!s+%!#4Y&3!{f'Q4FQ4GO4Q4HQ4IO4S4oQ!#3$@>!s`+KQ4LO4S4p!s@&AO2S4q!sV'NQ4MQ!}s'S4r!}v4QQ!|x,!|]'37O2S4sQ!|E%S4tQ!|;3!{x+!{'$WO4S4uQ!{R,YQ4OQ!zJ,O5!zL$!w=%1d!zU&4BO2S4vO3!zC'!sM$mO4!#TC&Q4lg00Q>S4wQ4^O2S4xf0g02@2Q4xO1O;!#G_%3YQ40Q3aO2S4yQ!#E7$4e!s/$<O2S4zQ4i!s4%f0!|o05!#>H${O4!sH+Q37Q4{O4S4|!#Hp'4}!#Hp3~!#Hp&!sB&1Q3~!#Hp%!t=-Q3m!ss$Q!ss+VQ25!sH040Q3jO4S4~!#Xn$3~!#Sr$3rQ3~!#EE640!#EE+50Q3t!t[+6!tL35!t&%Q4~!#Bk%!tG0y!sC-g00RES51g00DMS52!te$wO3S53g00T6S54!s9$!#D?-!t803!ss'Q4zeO3Q!#Ci'!y#&!z6/!yd/!yK1!#7s%Zf5O1O2Q!#4{1!#4\8Q3^Q!#B25]!#Au3!#BM1!$0T'S55!s1,6O!#Ar257!#Ar%57O2O3S58g00CaS59Q52!#A$+1]Q1^O1S5:O1S5;!#AV+!sy$2O3!sQ-_O1S5<!sI&5<!s}%=Q3`O4S5>Q4BQ1S!|}1!~l/pQ!~<0sQ!#=15!w%D{!v}0S5?!$4V8!vZ'aO1S5@O1S5A!v7,BO2S5C!#988!{M$!#8}&58O2S5D!#8}&Q!#8x$4]O2Q5DO3dQ!#8m&Q4dQ58!#8h-!#8K&Q!#8F'!v?$O4O2S5!#]&%4hQ4k!s^%5EO3dg00NlS5F!z`$zQ4lQ4w!vp4!s+5!#7;&!|~,KQ1LfCO2S5G!#JY-!#7Z:5H!#7Z;4O!#7S05I!#7S%!vb$!s[+!#Bm%g02A;Q!#4_%O3O2Q!#B\;!#7d6!u7%3J!#3%$K!#7l&5L!#7l;!sX%5G!uR%WO4S5M!yL5g02AX!te1!}W1!x{;O2i2X1tpB012X!#3;,1!|P$7!#<t$!#5~%f0O5!#3D+!zV&!t#9!~X:!$<'4!~[5!$<a1!s/$5:!{?'N!~]/O!~p3!s$3S5P!#3$&P!~%%Qg00WPS5Rg00X<S5S!~Z&!#MM-!s~$!~u1]!#N;$5TO1!sN-N!sN,13!ts$S5U!#CY0]Q4<O1S5VO1S5W!td'XQ3_Q5UQ5X!td%YO4S5Z!#3d%!vw&31!#@~$XnS5[Q1;Q4{Q1[O3S5\!#Dj6]!s/4`!t:%]!v35^O2S5_!sl6!#3I-`O2S5an010!s#$20000S5b!#3ZFQO2S5c!#3Z15CO2Q5c!#3Z3Q!#3ZAZ!#3Z'd!#3Z/QO1Q5d!#3Z$Y[S5e!{v$!#3W6!~[/5IQ!~2/5K!}v6!}D/!|{7!#@6/6!~%%f!}%4f0!}$;!|{$6!xO%Q5\!#BZ%5CQ3vQ5!~M%YO3O3!s?,4vO3!wP-101Q5bg00[oS5gQ5\Q5BQ5^Q5`Q4B!yn$Y!#oc%5^O2!s1'`O2O9O4!t@$1!#Ix$f0O2S5h!wT&!y}%5f!y}$f0O3!tq$!sA-!un/8O2S5iO2S5j!sV,!#z+-!#4|/!s+5!#7y9FO2S5k!#7yE!#7v;5J!#7v/!#7s%E!#NZ+N!tH1?Q1AfF!#cG%5l!#7vJ5l!#7c%!#7`Bk!#7`'!y`B9O2S5m!sT%!#7c0!y@$f1Q5_Q!}H3!#{y:i2Y2KbpB112Yf!x4=7!t=$!#3]$nQ3!#m&$_YS5oQ11!#FT%5jO2S5p!#i[&1g00_<S5qf0!sG&1[O2S5rO2S5s!sj$!#Gu$f0Q5ig00`5S5t!s1$2B5!yQ$Q1=Q2Kg02C;S5ug02CaS5vO3S5wf0Q5wQ5oQ2KQ5uQ2KQ2Kp-0f0g01idS5xQ2GQ5xi2Z1cn0112Z0003!v/%i2[1e!tJ$[g01gXS5yQ5vf0O6Q5xg02DGQ5x!$GF$212Ti2\3Heq!s3$\!#LD$g02Df!#hq$O2dO3O2S5z!#e:%1Q5qQ5iQ!u_%{!u_$Q!vF%5r!v;+Q5q!vy&:O2!|m%|!v211ZQ5tQ1Zg02EB!$Eg$!$#=+F!$#=,3M!#}t$5}!$#64Q!$#1$F!$#1$F!$#1KFfF!~m%!{X$!$#1&3DO<f7O4Q5}!#~~5GO2S5~O1S60Q2XfI!#~~35!#M6%1lfI!#~~161!#~~B60Q22Q5~!#~~K5~Q5~!#5&&~!#~~&IO1Q!#~f$IO!#~f@Q3IfI!tz'!#~a'I!#~a'BO4Q61Q27fJ!#~a-J!#~a9JO2S62!#~a162!#}O0!s7$S63Q62!#~a,62!#}R-63!#~a8KO2S64O!#~d,L!#~d1L!t;1fLO2S65fL!#~d,L!t805!#~d2M!t,&!#~a8!#~[4!$GZ$!#~V+!#~?YpQ!$FQ%YO2S66!$Bs&!s^@66Q2yg014O!sl$!sf%qO2S67Q1;O3S68!$Eq+!#~g9!$?5,!tH$9!xU$Y!$V3%f!#|j$!#~&5!s+$P!s+$Q!s+$!#}i/!s+$!#}`/!s+$TO3O2S6:!#3M/m!$W7$6;!#3M$!{W&C!sH+!$@s%6<!sF&!$@v$f1O3S6=!#^&%6>!s>&1f0O3S6?!sd,2f1O2S6@!sd$S6A!sX%Q6A!sX&3f!s>$B!s>%g019^!t@%f1n20!#9W&120!#6W&]1m!}>$]i2^1n!s1$^S6C!u/&6!$AZ$]!s+$^S6D!#8i%mf;O2S6EQ1Z!u1%F!z@'EQ1ZO3S6Gg01\Q!#3r+IO2S6HO1S6IfIfH!#:J%6HO2!#:U/!$U-%!#>y0IO2!#>v-Q1\fEg01^IS6J!#5&%6IQ6I!#4l16HO2S6KQ6KO3!#4[CIQ6K!#4VI6HQ6H!#3g%6HO2O<S6L!sh&6LO<!#8C+I!$8Z3!uA$pO2S6M!#8J;I!#8J$I!#8JKIfI!#8J%I!#8J2:O4S6NQ6M!#8M/62O1S6OQ2XfL!#8C,63!#8;%L!#8;2P!v^DOQ22!s~$!vcK2Q6!#F?&62!#8;&L!#8;'L!#8;EL!tz'!#8;'L!#8;'EO4S6QQ6PQ27fM!#8>-MO!|Q$R!#8A5MO2S6SO2S6T!#8D0S!#8D2!sK$UQ6S!#8D-S!#72/U!#72'S6V!#8G/N!s;%WQ!#8G'OO2S6X!#8J/O!#8J1!sI$YfO!#8J,O!t>0Y!t>-Z!s[&PO2S6[Q!#8P=!$805!$7~-!$RPBx!$7P+!$6{@!yQ'1f0f0O!$i2$<f0f7O1!#7;q4Q!{W%!xl0!x]+6TQ6VQ!wB%6XQ6ZQ!v>D!$;K6!$\{$bQ11f!w7$\!$\_-S6]!$;`Y3OQ2}O7S6^!$:v'6^!$:vG!y@%1Q1CQ3QQ1Ff0f!$&Q$6_!s:$RQ1Ff!t{&`O2S6a!$Rt4f0Q1AfVfP!$:s<!wZYfBO;!s0$Y!s6%!s2-Y!u4$Y!#;$&nQ4:!#HL+!#Ka+Q5s!s@$!#KG,Q!#I7-{!s^0!#I+-|!s^11ZQ!#=H,6;!s^%1!#==06<!s=&IQ6=O1!#=,&b!s7$?O!t&'6@!sM$S6c!#<u&c!sH$B!sY'g01\0!#<n>!te$6!#5r$S6d!tV&6!#OE$6!s+$7S6eQ6F!t#$GO1g02FMfIf<!{Lp3PQ!$@i&V!$@i$!xtxf;!$7L$HQ1KfI!#9Y,1!#nz3!#V\QJO2S6f!sx,S6gO2S6hO2S6i!#VeP!#VU$F!#x91!s=&I!#Vl:!#I~$jO2S6k!#xI+6l!#VkA6k!#gP&6m!#VnA6fO2S6n!#VqH=!#YW&\O4S6o!#gV-a!#r/V!#r2-!s5$4!#qk/S6pO!#bk26q!#ex%6q!#?'$rQ!#qu-!$3o'1MQ!sd$!#en+!sA/45!sA,3]!xO'Q!$D}%!#@2-sO4S6t!#r#/!wE/!v~86i!vk+6oO4S6u!wR%v!#qP:]Q5@O1S6w!u_+2S6x!#diE6rO2S6yO!#di1aO2Q6y!#di26r!#di@!u]$O4O2S6zO!#di,!s^$6zO3dQ5F!y%$<!#q@bK!#HJ-S6{O2S6|O2S6}!#qF86~!|gBG!|g9JO2S7!$'J'!|j2!$HR$71!|g$S72!wk$73!|jB71!#`W=p!|TG>!|T/7!#`G-!xb;!#g&%X!#pv%6nQ!$C4'6sO3S75O3S76Q6hg00SXS77Q1<Q7!$#W3!~F$!#Lb-6hQ54!sv$]!sp$Q3tQ!#5G-O6!#qy-!{#&!tt9!~JF!#}S7!#nG4!s%45WO1S78O1S79!~i-7:!s3/;O!#3127<!s95=!#3D%7=!~=$7>!#3D/!#}`'1MQ!sd$!#3D+!#~F-!t:$!#3D/7:O1S7?!#3G%7?!t'%@O4S7A!#3B;!yu8!|=262Q!${]'O2S7BO2!z=-!#3_$!$8,9!#3T/7!#}sF7>O2S7!#}s26xO2Q7!#}s37>!#3T@7!$7;'7!#}s/!s^$7E!#3T>!}:D3p!}:=6}!}:+7!~/$F!vB+!u{;!|m3j!|m,7@O3O3S7GQ7BQ!|e&G!|e4jO!wm0Q7B!|e$j!x{$@!|e&!sI/!|e$!$Rn%G_Q6hQ3\Q3]!yg,4<O1S7H!yg'H!yg%IO2S7JO2S7K!vX$=!$4v,g02HgS7LQ1JQ6{!#9V0!s%~!s%gX!}^3!s$~!s$&S7MO2!vv%2S7N!$Vp'!$7g$1JQ6gQ1sO2!#Ii%!}I+7Lf0!s]&Q!s]+VQ!$^u$!sI'!sf&!t10OO2!yD'hO2S7Pg02IEQ6g!$8#$!t10Q7P!t2+O!$7V%!sE1g02JV!s4$J!#9C%!sO/7K!s5&51g02K<S7Q!yy$!{;+IO3S7RO3S7Sg02Kh!sD$]!s>$!t[+7SQ7OQ1<!$7i5!}VE!#4s14!{a,S7TO2S7U!#4v/7FO4S7V!}]@!$8'H!s2+!s%74=!xm,W!y$5!zE4S7Y!#8}&Y!}7%ZQ59Q7Q!$8:07O1S7[O1S7\!#8r,X!#95/1MQ5VO1S7]!sI-W!sI&7IO4S7^!$8<5!#A-BQ7N!#A/270Q!#@Y$Q1fQ!vr+!#EK5!s%-!$'{$S7_O1S7`O1S7a!u|+2S7!$'KF7ZO2S7!$'K27CO2Q7!$'K37Z!#92A^!#92'!$'K/!s^$7d!#E`nL!#E`/7e!}d%f!#E]87g!wU=p!#EV6KO2S7h!sL'!$#06LO2S7i!#D>$PO4S7jO!$8'P1KQ7i!|n/kO2S7l!|n+S7!#Ki67f!$8'$7n!#F'A?!#F',!su%o!}]'b!#<<D7QQ6|Q7RO3Q7N!$7v$!#;<%M2S7pg00ZeS7qQ!~n$!#:p5N:S7rg02NWS7sQ1EQ7kO2!u]%t!$Hb'7u!$Hb0EO2S7v!su+Q7pf0Q!v0$!s[,!sX07rQ7s!#7D%7vO2S7w!s4'UO2S7x!tB'yQ!t:&1Q1E!#8i3rQ7s!$$s'7l!vW$1!tD/V!sb&7T!sb8!$s;%!t9%z!s]/!#9U/!sQ&Q7T!sR'{O2Q7xQ5tQ7Tg00aHS7|!t3$!#mH&K!#mH3KO!#mH%7!#~l<K!#mH$K!#mHKKfK!#mH%K!#mH2<O4S7~Q7!#~o07iO1S80Q2XfN!#~e37iO!#~e&N!#mP18!#~eC80Q22!t-$!#mPI7i!|U$5!wf$i!#mP&N!#mP'NO!#mPDN!tz'!#mP'!$=H$<O<fGO4S82Q81Q27fO!#mP-O!x3$83!#mP5OO2S84O2S85!#mP/8!%:''!vJ&!sK%6Q8!%:7-84!#l8-86!#l8+87!#mP/PO2S88O2S89Q!#mS'QO2S8:!#mS/Q!tD1!sI%;fQ!#mS,Q!tA0;!tA-<!s[&RO2S8!sE$!$~`<!%='22OQ2PQ2Q!%Iw$!%I,+2YO1S8>O2S8?!sB'ZQ2TO3S8@O3Q2]O2!#k+&O3S8A!#k1'!#jj[!$~t94O6S8B!s[<{!s@<!s=:!%C]G!$$I-2~O7O7O7S8C!%E<Z!%%vE!%Dv'8D!sVBsQ2p!%&N,8EO7S8F!ti,!tR[g02O4S8G!s7$q!v&'sO3S8H!$'e%!#M}+3S8I!$+TG8I!vn2O8!#p-H!s+$?!s+$@!s+$Ai2_4__p4!s4$_!{361Cf2Q1Cf3!|A$Cf4Q1Ff0!$+{&5!#<^$S8J!}|&1Ef!s6$K!%Dw$1O2S8LO2S8M!sG+Q1KQ1?!%E<$S8N!#>K,8O!#8C$8O!t-&!%EQ?!%EK/!s+$_f0Q1wQ1uQ1tQ1kfXQ1AfOfRO8!#l3p!uk$6Q7wQ5tQ1EQ7|!s+$~Q7}Q!#64/!#5}'85Q87Q!#4_$8:Q8<Q!#3[?!$3Z{!%P_,!$4/F!$34J!xE%EO2Q2C!$3%u2!$aZ&1<Q7yQ7{O3eQ7pQ7vQ7UO2g02OW!s3'O6Q7qg01;nO6!#P`$PbS8PQ!#C=$3S8Qg02QN!s6&!s~,8QQ7{!#PO8!s+%!#Gt>!#RO01JQ7e!#SV/8R!#Lf3hQ!#Gb$S8SQ1fQ!#E~A!#P]<]!#PT3!s>155O1S8T!#P;38U!s95V!#PN%8V!#4<$Wg02RXQ8P!$U]5!sf$!#P@,E!sA-T!sA&5=O4S8X!#P8/!ue%!vq&!#Ib,!#IQ77t!$Ie/S8Y!#at9!#Oh+S8ZO2S8[!#OkE8WO2S8\!#Ok2bO2Q8\!#Ok28W!#Ok@!u]$O4O2S8]!#Ok-!s^$8]!#OknM!#Ok/8^!yy%_!#x0U!zr08^!zr1`!#nc8L!#xL;S!#O~'!ws%a!#YnQS!#8Y-b!ss%!#O{$8c!#O{58_!#O{$8d!yP1p!$P/2!x{;!#Oa-!#3$%lO3Q7t!$`Y0!z3&!sl9Q!$`YM!#Wi,7[!}43!s$3S8e!}D'e!}D%fQ5RQ!$_y'!#Z\'7\!}=8E!s<'5U!#m?%!s/$!sq%gO4S8h!}N&!uV&!$Yg%[Q1;Q8RQ7vO3S8i!|z4!}$+_!t|1jO2S8k!sU7]Q7`O1S8l!sS,mO2S8n!$^|18o!}jGfO2S8p!}j28[O2Q8p!}j4f!}jBh!}j+q!}j0fO1Q8q!}j$!$^w6!{@/!zY/!zH3!#S95Q!{?$1!#WK/!$^PP!wg+q!$^B'8[!$^[+8g!$^[,8[!$^[68oQ5gQ8iQ8ZQ8jQ8m!$^V%8g!#Oq%!x;%r!s4'm!$^Y%8iQ31Q!$^O18`!yA$!$^O<!#3c$!#4k'O!#4k-!#3w-!sm,!$^fdP!#5x0s!#5#$t!#5xcs!#5x0u!#5x8O!#5x:88!#5x/!#5uP88!#5u-v!#5u,!#5r6t!#}q@!zM,v!zM:Q!$_=&8kQ!}a3!$_=<`3KalpB112`f!x{FN!x{@S8w!$OG$26!#Tw&EQ7wO3S8xdS8yQ8x!#]9&w!sD$!$OG%!$__&!t@7Q!t@4S8z!tC$S8{!xD%|f0O2S8}!$]/-1!#^+$6!t23!xq$1EO2S8~!$^2-8|!t_/f0!sJ%90!$^'08{Q5tQ8{g02SDQ!tV$!#^D+Q!#^D,8;!#^=$91!#^=;QO1Q22!s,%!#^=GQfQ!#^=%Q!#^=2BO4Q91!$^'5RO2S92O1S93Q2XfT!#^D392O!#^D&T!#^D194!#^DB93Q22Q9!$LnL92Q9!$Ln&9!$Ln'T!#^D'TO1O!#^DBT!tz'!#^D'T!#^D'MO4Q94Q27fU!#^A-UO!$^'8UO2S95!$^'1!s7$!vA05O2S96Q95!#^;,95!#\x-96Q!$^'7VO2S97O2S98!u@$:Q1EfW!$^-1W!t>1fWO2S99fW!#^5,W!t;09!t;2fXO!$^-:>!|W,\!#6a/9:!}t%!vB%9:!s1+!|p$9;!v['!}@-^O2S9<!sj/=!sT$!#UL0f2Q2MO1S9>!#Ru~y!#Z&%!~f$9?!#S$G9?!#S$S7H!~,%7H!$_36P!#S04i2a!%^=%!s~%a!s+$!$_DR9@!#4g-8{!#4;%A!#4_$6CQ6Df0!#6#2SO!#7A7S9BQ!%{Y$S9C!yX'B!yX$S9D!#4l+T!#l23TO!#l2%9E!#4s;!}>$2!s,%!#4sGTf!%`S$1fT!#4s2EO4Q9E!#4s/95O1S9FQ2XfW!#4i,96!#4a%W!#4a2!%kfC9FQ22!s~$!#4aJ5Q95!#4a&5!#4a&W!#4a'W!#4aEW!tz'!#4a'W!#4a'PO4Q9GQ27fX!#4a-X!#4a9XO2S9H!#4a2H!#4a2!xg$IQ9H!#4a-H!#3L/I!#4a8YO2S9JO2S9KQ!#4a'Z!#4a1Z!#4a1ZO2S9LfZ!#4a,Z!t;0!%kO3[O2S9!%kO:!#4d,_O2S9N!#3{-O!#4g/OO2Q!#4\7a!#5E0P!#5/%Q!#4\0Q!#4U$1!$X>7!#l3-!#f\?!#gT$t!s/'s!$l6&!tM,RO3S9SO3S9TQ2x!sO&!s^+2sO3S9UQ9RO3!$\FG!#gC$S9V!u0&!wR&Kf0Q1Kf!tH0WO2S9X!v6%!$Xm$S9Y!|C/!#e}-S9Zf0fbQ1L!$yL%!#5?;!s+$!#54S!tw+Q1LQ1KfT!tW-2!x&,TO2S9[!u</\!#C/'!sb+U!sF/]O!$5a$!#KOT3mO2S9^!$&o89_!#K3Lf0!#G6-!#K/1S9`!#K2%U!#K2:!#>f$a!#K5[97!#K5,9b!#K5@9^!#Z%$9c!#K8D9!#R_:Q8k!#Jw:!#GX$!#9T+U!#9T3U!#9T'd!#9T;U!#9T$U!#9TKUfU!#9T%U!#9T2FO4Q9d!#9T07O1S9eQ2XfX!#9T-8!#9T%X!#9T2f!#9TCeQ22!s~$!#9TJ7!w~$!#9T$7!#9T&X!#9T'X!#9TEX!tz'!#9T'X!#9T'QO4Q9fQ27fY!#9T-Y!#9T39!%}m29!%}m+9KQ9!%}b-9!%}b/9!%}b9ZO2S9gO2S9hQ!#9?'[!#9?1[!sm,Mf[!#95,[!t10M!#952\O2S9iQ!#95C`O2S9j!#30-k!#95/k!#95:bO!#Q,39l!#92u!#yZ'!#8l$mQ2xQ!#yK+!#8SGnQ!#8S/?f0Q9W!#6M%?!#8A&o!#zU-!#8A0pf0fcQ1A!#8A~!y&%Q!#7N$KQ95!#4Z-q!#8'+!sL$1Kf!&^6,S9rO2S9sQ!#8-X!#\W+LQ1KfW!t#/tO2S9uO2O2S9v!#\Zb9u!#8N=!#8K%VO!%<e?WO2S9wO2S9x!#8UL9^!#k;&9y!#886v!#\G:7z!#7x%S9z!#7{Mg02TPS9{Q9rfUQ9a!#8}3sO2S9|!w$%}!wF0!x8%~O2Q1\!vZ1~!#\:/!#9,'V!#9,3V!#9,&:0!#9,;V!#9,$V!#9,KVf!$:b$1fV!#9,2GO4S:1Q:0!#900wO1S:2Q2XfY!#YI4w!}3&l!#6s$!#98,:!%&qC:2Q22!t-$!#98JwQ9w!#98&w!#98&Y!#98'Y!#98EY!tz'!#98'Y!#98'RO4S:4Q:3Q27fZ!#9;-Z!xQ$:5!#9>0gO2S:6!#9A0g!#7p+hQ9g!#9A-g!#86/h!#86'S:!$8R0[O2S:8O2S:!$8R,\O2S:!$8R0\!ss,if\!#9G,\!t70i!t7-;!yq&]O2S:<Q!#9J:!#Ja&:=!#93&P!#93:c!#934:>!#930S:?!#96K!$5}8!${t,!#Y<\!#KI'9RO3S:@!$5f&:A!sdA:@!$6n/O7!$4=HS:B!uf&!$}7$!vg&!&bS%9Wf2O!#\=-!#:C+:C!$}=$df^!$wG/!#:Ekf<g02UgS:D!~&'@Q1;Q9}O!&iA$Q!#Z,$9!$|G$S:EO2g02V@S:Fp-0Q:Dg02W:S:G!se0!#5q1!#;K%tO2S:HO2S:!%BE$!t00:I!t0&Jf0!zl'tQ1AO3S:KQ:Kg01MeS:L!tD$KO2S:MO9i2b5lemm!&dS$bg02WkS:NQ9|O1Q:DQ:E!v~$s!{j$O2Q!u''Q:GQ:JQ1DQ:!#Us$f0Q!t4$Q:MO9!ss+YIS:O!#8&&Q!#5e$!~r0!~c+:6Q:7Q!}Z%::Q:;Q!|`;:=Q!{i'!&X+0!$B&1U!s+$WQ2\O3S:PQ2T!$Ao%S:Q!sS&:Q!$A{+O3!%-,1!%,{$cO4!&BU}!%&X$!&,T%2S:R!#bn'{!&_;D!$?\+g02Yi!tSU9m!$85M9S!%4,/O7S:S!$?3O>!s+$?!wz01CQ8Kf3O2Q8MQ:D!~5$?f2Q1Kf3!#BN,:TO!%IY/:Tf2O3O2S:U!$>6?!&\a%f0Q1xQ1LfdQ1Af[f^O6!tr$!~hrO2!~9$ZM!}4'r!}4$!~6'JQ9~Q!'$q'g02ZgS:VQ11!#ef2V!#8S5W!#ei$:XQ1JQ:W!sn$S:Yg02[CS:Z!s9$M!y`+1S:[!||j!$?KI!#k=J:[O2!#KjA!#8&%:[!$>]DS:\!wkT3O4!y\'YQ:X!#J`+J!wK0W!wK6]!w=&^!sV$=Q11!#x=$3S:_!xT,!#JP'!#^k-2S:`!sd&a!sY$!#|$$!#X<&!t^%^!y0&1ccS:b!so,X!#^'0!yY$!'03%Q1N!tP&cO1S:d!sq'`Q1Kg01dDS:eQ1Ng01daS:fQ!tT&O2Q:a!#O7%!%67$e>S:g!sE'!#B]%!t~%h!#<^+!uT/Z!uT1i!sT&j!sd%:j!t6&!t/,eS:kQ!sN&!t/$!u0$2S:l!#Bc&N!t/0[!t/1m!t/&n!#>1$:n!#:1%!t/+fLS:oQ!sN&Q:c!v%'f!sy,\!sy1p!}E,!sl+g2S:qQ!sA'!sl+!tg/]!sl1r!sQ&r!sl'Q:fQ!s<'!sa2^!#5'-sO2S:t!sN+:bQ1JQ!#ht%S:u!s}&d!#3F,!#W%$S:vQ1KQ!xG$!t:$v!xB'1J!s3'S:w!xM,Q:g!s>'Q!x=29Q!sU&x!w~&x!w~0Q:k!sI'Q!wn29l!s`&y!wW&y!wW0Q:o!sI'!wR0:>!w;3Q:q!s<+!w60!}D-d!}D6z!sY&z!w>0z!w>0!si-e!si4!w@0!sM'f!sM6!|z'7!#\<$S:{O1S:|!ty'!sa'g!sa/S:}!wk&7M!tg$}!ss$!wk&!s3'!wh0!s;%!}2&!uZ%~!}24!t8$h!t80;!#gf$S;1!sd%;1!t+&!x2,!sI&Q1F!u;&2S;!#LN$!s7%!t&-iO2S;!#<k-;4!t,&5!xW%;5!xW4!sI&Q:{!}'1!sw$j!t{16!tX&!xn0!s<'!sg+!t`/kO2S;7!sj/8!t`&9Q;8!xl/!s?&!sg3l!tP1!$$O$S;;!xj'!'-J%;<!#6U,!%OE$S;=O!#^^'W!x?&1Y!uV$!s\'>O2Q1Z!x:,S;?Q:g!sF,@Q69Q1w!sC'AQ:k!sC,B!x]$Y!#@k%C!s4'Z!w1%1Z!w10S;CQ:o!sc,DQ;=!tk&;>!vp-S;EQ:q!sN,F!sN,1ZQ1W!sN,G!s_$!s=%!{n+LftO2S;H!#4/2!sA$uO2S;IQ!#4--;I!#4-,!s3&S;J!{D1!s>&Q!#9E6fvO2S;K!s_&L!{+&L!#483!sI&Q!#9$6fwO2S;M!sj&N!zi&N!zi5M!#4B4!sg%xO2S;O!#4L6!s<'!#8\3fyO2S;P!sD%;P!zI0P!#47/!sT$zO!#3z'f5Q25Q2KQ!'2|%!#=&%heS;QO1S;RQ!%Ph+!sD&S;Sf=!s\1Y!s\$69eS;TO1S;U!vz+f8!vd$f8!'<Q&;VfE!sc0!#4<%:~eS;WO1S;X!sc,@!sc%@!sK&S;YfMQ!tg%Z!sL,!$-a$fH!tn+[fU!sL&\!sL,P!sL%P!sL+]!#`4'p+01A!#`72!s;%!#`:%;^!#`::!sb'22!s0+!#^4F!sS$!s'$!#]I$!t<&!#`I0qO4Q;^!$:s4p+01BO2S;_O1S;`Q2Xp+01D!#`V3;_O!#`V%!sF&!#>o,3S;a!#`YB;`Q22Q;_!uKKQ;_Q;_!#_j%;_!#`Y%!tJ'3H!tW,O!#`_A!sM$!u--!#`e&!se'!#`h$|O4Q;aQ27p+01E!#`h,!s6&!$,V6!sA%2S;b!#s51!s7$!v\0bO2S;cQ;b!#`},;bQ!#Of,;cQ1!#s@5p+01F!s;%!#`w%p+01G!t?1!s9'!tA-!s9&S;d!s0%!tE+!s5$!tG0d!tG2p+01H!t?&!$rN8!x$'!s%:2OQ2Pg02\PS;e!#Wa3!$rn'!s%-8>O1S;fO1S;gO1S;hO1S;iO1S;jO2S;kO3!sm9;iO2S;l!sE,!s<%gO2S;m!s:1fO2S;n!sg,8?O3!s$'Q!tu,!tl';jO1S;oO2S;p!sB&;k!tS3;mO3S;q!sF'nQ!'?:$!#Yo$!#ZS'\!#ZE,;r!w-$!#Z@'!%aE2!s+/!'?C%4!%a[%9O2O4f2!%ao/7O2f:!%al+!'?[$!sj/!sL$6O2f5!s2&:!sl$3!sF08!sl3O4S;s!#[i~Q11Q16O2S;!%fy'!$wR9<O6O7S;u!$u~C!s=8g01i@S;v!txV!$AH$MO2S;!'=n0O6!tZ,!$4wD!#gz%!uh$43O2S;xQ2sO3Q9RO3!$4l'g02]<S;yQ11Q;w!sU&5:O2O3!s3'TO2S;z!$5%'O8S;{!v3YQ!v-]!#?p$|!v-2S;}!v1I;z!$7V+!uc&|!x|'_!uc-1]Q16!#FW$~!uh/<0!${uY3O!uTBtQ2pQ;|!$FL+!vxZ}!y2O;xQ9S!xt-!v2344!v2%t!uz01!tjD!wI@~!x'0S<2!suC!yDW;t!y93<3!%$xZ!~v9=O6!xABsQ2pQ!#hL'O7S<4!wcI2!u31S<5!'GE$!s$,!#gFLi2c4__x!%#G$ci2d4__x5!s4$di2e4__x!%l&$ei2f4__x7!s4$fi2g4__x8!s4$gi2h4__x!#nB$hi2i5__x1!#Ai$!'?O$!%$d&!#=5F!#FE'3O2S<6f:O2S<7Q:{Q5x!#Ic%!#M4+Kf6f3O!#V>-!#UX&f;O2f9!#P2,<8Q:c!sj+S<9!sm%f:!#Mp'f;O2S<:f8!#M^,1CQ<6Q1Ff3!#JP&!s_'Q1Kf9!tP$!#]3-Q1KQ<:f5!tG/;!t8,EO3S<!%>K$1f!$U2$!ta-=Q1CfBQ1Ff8!u1$!#A:%f8!#M4,!s+P!#kb6c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$!'dQ$!%'J%f0!wW%p+01!#Wx$fA!#6i$<>fPfWfOf^fVQ1LfA!#D@%Mf]f@fUf\f<fcfdp+0!#Cx&!'Fm$Bi2j!$SA%!%+'$ji2k!s7&7!s7$k!s='l3z2!#mQ$li2m3H!s3&mi2n3z25!s3$ni2o3H!s3&o!#hU9oi2p2H!%|y$pi2q2H!sp%qi2r3H1!s?%ri2s3H1!s@%si2t3H!'H_%ti2u2r!|c%ui2v2q!s2%vi2w3H24!s3$wi2x3H!$Ue%xi2y3H!'51%y!sk'z3H!'J%%zi2{2r!sE%{i2|2q!s2%|!s+$!#jx$Gi2}3H1!v2%}!td'~3H1!uc%~i302r!tp$30i312q!s2%1i323H1!td$32i333H1!td$33i343H1!t9$3!u+%ri353H1!td$35i362!'6Y$36i372q!s2%7i382H9!s2$8i392H!x$$39i3:2H!to$3!#3m$qi3;2H!tn$3;i3<1r!s1$<i3=1q!s1$=i3>2H!tk%>i3?2H!tj%?i3@2H!ti%@!sr$!'T&$TpB012`Q7LQ:!%\o$f0!#sV%Tf2O1O3O;Q9b!s;,!#\v+UO2S<!'HM,S<@!sM,!s+$`!s24`!tC0!#~$$8w!%{v$!$iN:8}!%|s-!$h_18~!%}R-!$hL-90!%}R08{Q!$[V,9A!s^%6dQ6eQ9CQ1IQ9D!%yA[9\O2S<AO2S<B!$;Gc\!#a,$!$;G>S!$;G@TO2S<CO2S<D!$;G'S<E!$LyR<C!$?E,<!#QB$!$Ly;<B!$q0I!so$!$Lv0S<G!$;|&n!%[[Y]!%#S5!s8%5TO1O1S<HO!%#P2<I!s95J!%#c%<JO2O3S<K!%mP/!%Zv-!sd$!%#h+!sA0H!sA&6sO4S<L!&lO6!yiC1KQ9[!'k/%S<MO!&WV<!xG'<GO4S<N!%2H9!%#m,<OO2S<P!%#\E<KO2S<!%J/%!%#\+nO2Q<Q!%#\2<K!%#\@!u~$O4O2S<R!sx&hQ4k!s^%<R!%2HZp!}#c<@!}#ET!$Vm;5O2S<S!|u-T!|uP9q!|eA!sR/<@!sR%!|uH!t#$!|u3U!|u&!xk;O!%p10<AQ75O3S<VQ<M!%o~%<V!z_-!#yy,S<WO2S<X!sP9!$7n$<A!#D~-O2Q<XQ54Q<A!%z7-!s{/O6g00VRQ11!uX+O1Q<W!|+'K!sQ'!s|/S<YQ!$,a$<YQ<Wg02]_Q!$^F+!sQ+3O4O6!%{A0!|L&!v=9!%4aB]!#4:9!%?A3!s_04Q78!#410Z!s3/!%5FD<\!#4a&\!#4a$]Q5Rg02^BQ!%zr4!sv$!%h~/18O!&n;,!tK$!%5W+1M!uY6!%}4-!tP%^!%5}%<^!tP%_O4S<`!#5L%!vr&!&n7%2_4S<a!%%R%<DQ1\O3O1S<bQ1dQ8k!%511<c!#4SF]O2S<d!#4S1<PO2Q<d!#4S3]!#4SA`!#4S'e!#4S/]O1Q<e!%51;!#4P>!#<D1?!#7|%!#7y>!#3K%!}g'!%5:I<b!%4n%<P!%5/+<_!%5/,<P!%5/6<cQ5gQ<bQ<OQ1cQ8j!%5/%<!#kM&1cO2Q8rO9O4!t3$!%4|,!x;,S!x;&!%5%0!sF+9x!sF/!%4ZdXO2S<f!vjE!sx6!#8T61KQ<!&=Z-<g!#8dDW!#8d;HO2S<hO!$hS[H!#BX-i!#8qMg!#8qM!t#$!#8q0!%4r1!}J6!%4r;3A2K1pB113Af!xk5a!~H+j!%4J%!yo%!#V[+=!s6-!$In&\O2S<kO3S<ldS<mQ<!'X+&<k!#I`+<a!%4j29!'%@$<n!%k/$S<o!%4B1!t4%!#Jf,!sj/<!$,g/O1S<p!%4Q-<n!tI2f0!sT1q!%4[09JQ5tQ9JQ7|Q9J!$Z3+Y!$Z33YO!#xw%<r!$Z3;YO1Q22!s,%!$Z3GYf!&w\%fY!#xh2JO4Q<r!$Z00gO1S<sQ2Xf\!$l:-h!}'$lf\!#xM1<t!#xMB<sQ22!s~$!$Z$JgQ9!%B/&9g!$Z$&\!$Z$'\O1O!$Z$B\!tz'!$Z$'\O!#x>&UO4Q<tQ27f]!$Y}-]O!$~h8]O2S<u!#x51!s7$!#x5-<uO2S<vQ<u!#x5,<u!#vl-<v!#x57f^O2S<wO2S<x!u@$:Q1Ef_!$lO1_!t>1f_O2S<yf_!$Z8,_!t;0y!t;2f`O2S<z!t0$!%kWK!%jhO!%h`D!%g?fQ8H!$N_G8H!%fik!s+$!%fa68JQ!%eu-8N!~'%8N!%e\hf!z=$f`!%e\vS<{!#5R19J!#4t0!&yV$g02_RS<}!sQ1g!#;n-~O1S=0!&mh'!%6'$:8!sI-=!#BP$!#h0+31Q<!#ZW$S=2!t%,=1O1S=3!#6=%1000g02_mQ<~O1f0O4Q=2!#ZO$f0!|J&\O2S=4!#7v'1O3S=5!$:V+!sA,O3S=6O!'{p,]!#6|,:<!#6u$=7!#6u;]!#6u$]!#6uK]f]!#6u%]!#6u2NO4S=8Q=7!#6x/<wO1S=9Q2Xf`!#6x,<x!#6x%`!#6x1=:!#6xB=9Q22!s~$!#6xI<wQ<!$iz&<!$iz'`!#6x'`!#6xE`!tz'!#6x'`!#6x'YO4S=;Q=:Q27fa!#6{-a!y>%<!#6~5aO2S==O2S=>!#7%/==!#7%1!sK%?Q==!#7%,==!#5l-=?!#5l'S=@!#7+/bO2S=AO2S=BQ!#7+'cO2S=C!#7//c!#7/1!sI$Dfc!#7/,c!tA0D!tA-E!s[&dO2S=FQ1!&fxR!%5`P9T!$#Q0Q9UQ67!%51O!tV&!ug&KQ9!$T',!s6$Y!#HN$3!#55-f0fj!+Sz$=G!#4hp!tW,:r!tW1!#J1$]O2S=H!ta&!%4W+:t!sS/!${E<!%3mL:u!#J6?^O2S=I!#J98!z,%_O2S=JO2S=K!#JC%S=L!#JFT=J!#JF,=M!#JF,S=N!#JIA9O!#JIM!t&$!#JI+S=O!#JL,!+59<!#G'$!#6t+^!#Fr3^O!#Fr%=P!#6{;^!#6{$^!#6{K^f^!#6{%^!#6{2OO4S=QQ=P!#6{/=JO1S=RQ2Xfa!$@O3=J!yz&l!#4c$!#7'-S!#7'CRQ22!t-$!#7'I=J!xD$5Q11!tH$!#7'$a!#7''a!#7'Ea!tz'!#7''a!#7''ZO4S=TQ=SQ27fb!#7'-b!y\%U!#7'/!#5j$V!#6y0A!#55+BQ=A!#6n-A!#5S/B!#5S,W!#6n/cO2S=XO2S=YQ!#6n'dO2S=Z!#6n/d!ss,Ffd!#6d,d!t70F!t7-[!yq&eO2S=\Q!#6d=9VQ9Zf0fk!%BH2!#4Zl:tQ9=!%Al4_!#AU-]O2S=!$du$!#XdbQ1Kf`!t&/_O2S=!s8-O!#XyD!%AZ'!sb$a!#4u>`O2S=bO2S=c!#4u'd!#4uUb!#4u-eO!#X=6!%AYF!sa$!#Ww7!#4QL_!#4Q,<y!#4J%f!#4J;_!#4J$!$KdKf_f!#_;%f_!#4J2!v]$gQ=f!#4J0bO1S=hQ2X!}X$!#4J1b!#4J'b!#4J2i!#4JChQ22!t-$!#4JJb!wq$!#4J$b!#4J&b!#4J'b!#4JEb!tz'!#4J'!#3~%jO<O<f[O4S=kQ=iQ27fc!#4M-c!sM%l!#4M0XO2S=m!#4M0X!~v,YQ=X!#4M-X!#3</!'-4,=n!#4M/dO2S=oO2S=pQ!#4M'eO2S=q!#4M/e!ss,\fe!#4M,e!t70\!t7-r!#4M%fO2S=sQ!#4M>nQ9pf0fl!%>T2!#B%m?Q1AQ!#40$tQ=M!%>A1!#3E$uQ!#4Ija!#47-S=v!#4FO!s+0!#fA6=v!#f1D`!#f1:==!sY%!#f-3!%=e7!s`0v!#B#/!%=\/!#3~BfaQ=_f_Q=c!#4z3uO2S=w!{[%x!u^1`!u^/S=yQ!'?1'1>Q=uO1S=zfb!#312!sw${!}$'!%;IC=zQ={!~wKuQ=u!~w'uO2O<!~F,=j!'?<-`!#6]-z!#6]%|!#6];`!#6]$`!#6]K`f`!#6]%`!#6]2QO4S=}Q=|!#6]0=O1S=~Q2Xfc!#6],=?!#6U%c!#6U1>0!vWD~Q22!s~$!v\K=Q==!v\'=!#6U&c!#6U'c!#6UEc!tz'!#6U'c!#Cy'\O4S>1Q>0Q27fd!#6R-d!yu$>!#c~5Q1Kfd!#?/,>3O2S>4!#d61>!&Pp2>4O2S>5Q>!&Pp->!&Pp/>5!#d67Q1Kfe!t?/6!sH%1!#Ud/fO2S>7!tT37!tT37O2S>8Q>7!tT/7!tT08!tT8fg!tD0fh!#e^1h!t81fhO2S>9fh!#8H,h!t50!%s'3iO!'R3>!&J#6!s%'!%791!$\+-8@!$\$$]O2!sM4m!$\j3n!$^4+[Q2T!$\e$S>:!sf8!$^C%!u_$;Q>:!t5;n!s/&8?!sy&!&S]1!$]s&!$]L6bQ11f4O2f2!$\:+!$\~75!$\~$!sJ+3!$\j-!$\eCj!$PLO~!$RmGq!s2$tQ:RO3S><!$U]+!#iXV><!%991!$Qx88O6!$VhG!ufQ!t:99!$S4Ct!u~0!#\X$:R!%jc$3S>=!v1b=!v11<5!uqG8D!$X9e9S!tC'!$V~o:!vpC:RQ2pQ!$cf'!tN/!wOF!%J&'!$VrU!s+$c!s+$d!s+$!#onH!#4P+<Q1Cf5!#5R$f4Q1?f3f2O2S>>!#7/->Q1EO2!'tR$!sZ&8!sZ&1Q1?f4Q:TO2S>?!s[/?!#6U,f1!#6T+<!&4R%f7Q1Kf4!#=B-Q1Cf<Q1Ff6!'mh&!sO$5f6!$T`E!$TNB!#qv9DQ1Ef!#]x&!#:y,o!#Fi1!u&+EO3!sR/foO2O2f7!s1$Q1lfqO1f9f8f:f<f=fiO>!#I~,P!#Ix3ai3B3z!$Q}$3!sK%z!s+$!'Q;P!#A]$!#>r/!#>c1=oO2S>@!#N70o!#;>'=pQ=o!#N7-o!#L~/p!#L~+>A!#<n/!&vX$>!#kK,fO2S>!#kK0f!sp,sff!#<j,f!t40s!t4-D!#<m%gO2S>EQ!#<p+>Q;!$\-$!#AL%;3!s1+1NO2S>F!s4'JQ;7!$\X%!yB/!%WG2;!&1I/;:!%WD:!';k/S>G!$mI$>H!t+2!%6M-m!sY1I!%2E%!%6:&>GQ!%5{-!sy&O2Q>HO!%,U/!s@&Q!%5h:o!t61J!ti&K!{=%>K!s~&!sw'kQ!sI&Q!%5]:p!sw1L!sw&!vE&>!%6C$!%,o-!sI&!%5Z8q!st1N!st&OQ1!%-#/!s?&!%5]8r!sj1!%\C%>QQ>!%-7+5yg01h4S>RQ!sG+SeQ>S!%2:+sO2S>T!%/7%!%2:&;HQ!%20/!%+B&!yY$!s3'!wV/!%2|'!%2,,;J!w4%;J!z20Q:k!%2\+!%1p,!%2G$DQ;L!vj4!%2G'!%1[,!%1o&!vP1!%2,31J!%1e';O!v6-Q>R!s?'S>UeQ>UQ;<Q;?Q;@Q;AQ;BQ;CQ;DQ;EQ;FQ;G!sY&!%6B&>VeQ>Vf4Q;TO1Q1wf;Q;QO1!zK4Lp!%,g$S>!%Nb%>X!zA&X!v3&S>YfBQ;W!sc6!sf'BO2S>!%H-,!x7&[!sp&[!{3&f3Q2GQ2FfH!%qb$i3C1apB013CQ2FQ2IpB113CfIQ2MO1!%ah^!$vCWuQ2xQ9!$nR&S>\!$yC-!t69!%bxD!%b=Fp!%b=0!'`^P!s/$3!$&d->]!$mB+6a!w{-Kf!}G0^!we&^!+kL$!#5i-!#yb0!$iN%GfY!yC%!$dg$!#;f/i3D2zhpB213!$i[$pp!$dB'33!tR/p+01@!tU/_!tU&_!,YZ%e!sf$!$fm%!s+$~!sl$!$dH$!$dZ$!$f9%!s2$!$eB$!$ef%!tD,2!$eD$;!s+$>!s+$?p!$e25!%YA8i3!,3X&!$f#$!sC%!%e<NFQ!%Xz':v!%X[$>`Q:wQ:ZQ:vQ:[!#>@?>@Q>AQ!#=:$>CQ>DQ!#<@$!%V>`wQ>`!#b]':x!yV$IQ:_O1!%Dw,!~v&Q1Kfc!#B0-S>a!#3$%b!#>3$1!y6$!%Ui'!sg':x!sE&Q!%Ui-b!sq/!#7s1>a!#7s/!t6&O2Q>b!#<C1a!#7k4!t~+!#Y5$c!tr&d!yl&d!#8%3!sI&!%Bs7Q>6O2S>e!sk&f!#<'%f!#<'4e!#8?4!ub+f!vU1g!#8V6!s<'!%T_7g!sg1h!sQ%>h!sg,fQ!s<'!sa2h!w-5!%GO$;5!w<21J!%L4&S>i!wG1i!wG'1J!s3,!wO0i!wO8;9!vW&!%YK%>j!wD4!sI&!wD3;;!s`&k!w9&k!#<R4;!w96JQ!#C%%S>l!w,8l!w,5>!#>I%>H!vn0H!vn/>K!vZ/!#Aa'!#D5'NQ!#D5'>O!vG&!#AB$!vG2N!#D54>Q!v<&Q!#Ck4P!#Ck:>!&>?,S>m!uj&!%\J%>n!z_5m!#Cd7;H!sm/o!sJ%!vQ2o!#CZ7;!'kV,S>p!sJ%>p!va0!s<&!sZ,K!#>R1Q11!#@TA!%OE7~O!#392!#?a'@O2S>q!z}1q!z}/q!z}7q!z}+>Y!wD-W!zZ8>Z!zZ&r!w4&r!w45Z!zZ6!tq'CO2S>s!z\8s!z\5!s]+DO2S>!%_T%>t!w-0t!zi/!sW+EO!~O,;RQ;SQ;UQ;VQ;XQ;YQ;ZQ;[Q;\Q!%L>1!'?83!s;%!$2Q%>u!%L>>!'?>$!s0+!%L>JK!s'$!#je$!t<&!#m]0{O4Q>u!%L>8LO2S>vO1S>w!%JR%!'?W4>vO!%L>,!'?Z2>x!#muB>wQ22Q>v!uKKQ>vQ>v!#m-%>vO!%L>+N!%L>-!'?`E!sM$!u--!#n%&!se'2O<O<p+01GO4Q>x!%LA%!'?l-!s6&!%LA:OO2S>y!#lL2!'n6%!v_,yO2S>zQ>y!#[f-y!#UQ->zQ!#lL6p+01PO!#lO-p+01Q!%LA4!'?i1!s9&S>{!s0%!tE+!s5$!tG0{!tG2p+01RO!%LAbQ!%L<4;pO!%Ka3>;O3S>|!#lh2;n!#lT'!%K88o!wY%!sS%!%K2&;l!s/&>|Q:P!se,!%Jf:!%I-D!%GrD!%E/E!$UO[;~!$UOG;~!%BoQ!%DID!%AoD!#Oy9<2!#OLD!#P\WqQ!#h6%s!$IV$!#Pg'!t>E!%B,D!%@|,!uN;5O6!%@h2!#hv_!+R~$f!s+$g!s+$!,8,$!%@1T<7Q<8!#AE'f7O2Q1Ff!#a-&!%>`'f;!#=l'f<!%?t0Q<;Q<<!%>9+>}!#3Q&?f8!sw%!#Rl&!#Ri+>}Q1CfCQ1Ff9f:!t9%!+G8%!s+V!%>ZsWO2Q!%>P:W!%>P%=f\fcfdfip+01O!#6#$!#QP$!#T;$j!s+$k!s2-l!s+$m!s+$n!s+$!%=x;!s+$!#Ru$!+X%$!,^b$!#T1$!,f6$u!s+$v!s+$w!s+$x!s+$y!sJ-!#j&${!s+$!%<{/!s+$!#U,4!#jf$!%<g$!#U9@6!s+$!%;s$!#UE@<!s+$=!s+$!#UQ=!%;]&9Q!%;]2<O1O9Q=e!%;[,9O!%;h09<Q1q!s[/!t0$A!s23!s+/!tB%3AQ!$_5%j!%:?$!$pC;o!%;\1!{:%!$oy-p!%;a-!$o\/q!%;a09JQ!$b,-!&=2$Q!$ak'=!%<8$!s4'1!$`n,!sY'!&~B$S>~!sK'3!$ah,g02`N!$a;+>~!&q1$Q=5Q=6Q!$_0$!$\E/!$\6'=>Q=@Q!$Zp$=CQ=EQ!$Yl@9VQ9ZQ!$W\y:rQ1KQ=!#M:,!#X|+t!v{$!$<P]9N!%89&?0!$IWF=IQ!$Vn2!$V/-!$H;$!$U;/!&bCC!$S\$!$Pi/!$PZ'=VQ=WQ!$OQ$=ZQ=[Q!$NWA!$A0%k!$A0~Q1AQ:s!#IC$<w!&Z7-!w]&=!w]ej!%$-_=y!$@S2=aQ!$Mw2!$@-D`!tN%!$@-6!xDD9{Q=]f^Q=K!$@/3tO2S?1O1O2S?2Q?0!&VL2=!'FV/Q!$LH$!$IR/!$IC'=mQ=nQ!$H:$=qQ=rQ!$G@@:BQ!&KQ&lffO3!y8qfEQ!&KF1?2O!&J</?!$o8$S?3O!&I<0!s[/=x!s[1=!%Ko$S?4!&Jq'=_!&Jq$?5Q?5Q!&Jl$?5O2S?6!&In&Q:NQ?1!&J^$?3Q1D!zU$!&J^4?4!sB$!$yi$f0Q!sy%!sn/O!w|'!wQo!#Bp+!#pWT!$wgC!#FW,!#JvY8BQ8E!sd-!&H4Q!&H--!ww$9!$+6+3!'`+$8LO2Q!&G`A?!$,0'lO2flQ1Af?ffO5!zuq!|t]>!#fo+!#a{$hO2Q!$%o-!#g$'i!#g$3!$&'2!$@f>!y@\>\!xn]!--J0j!zHU:@!$6W/Q2{!%#4Y!uz/>]!yU%6`!#Wd%!#V}$^f3O3f5O!$~zG!#3M'!wh/m!#kj5EO!-%[&mO2Q1Afmf@fg!&Nv/!z>;!&NvT;Q=M!#FY-=!#FDVn0112O01!%?G$f0!+_O$3Ai3F2b!#IL$FOBO!u2%!%[nA!sr9!sJ%!sl%i3G3sf!um$3G!s{%3G!s?%H3HN!tJ%!u\%!+[K;!t4:Y!tz1!t,,i3I2RD!s2$Ii3J1!t,$3Ji3K2Hn!u{$K!t#$O!+Yy$!+Yw'1012!,eD%!t/$[!s+$J!sR$!sX%L!s+$M!s+$!-+iAi3L2IH!t<$!s\%5f0O!%n1$5o").
Qed.

  (** From the entry (a1 not yet reduced to the byte). *)
  Lemma memchr_body :
    evt psegs POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_memchr) fc None m (seg_rom psegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_memchr ()) [] "#%Q]p%1p%2p%3p%4p%5p%6p'2g005hg002YS10g0034S11g003PS12g003nS13g0011S14g001OS15Q!s%1g0024S16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<p,2a0O2S1=O2S1>Q10Q!t:$7<S1?Q1=g007YS1@g0089g000NS1AQ14Q18O1O1p,3bufO2S1BO1S1CO2g008YS1Dg0096S1E!t]$!tU&FQ1EQ!tG%GO2S1HO2S1I!tB$0Q11Q12Q13Q!tc%2O2S1J!sv$9TS1KQ1JQ!sW%LO2!sV+g00:0S1M!s^,1O2S1NQ!tG&5!t=$O1S1OO1S1PO2S1QO2S1RQ1KQ1QQ1PO!t8$SO2O2O2g02a0!sm%1g02b8Q1NO1g00^^S1TQ1AQ1<O1S1Ug02G_S1V!sR$g01;FS1W!v6$!wD&@;S1X!up+YO1S1ZO1S1[g00BKS1\Q1[!tt$X!s%7!s]&]O1S1^O1!s$%S1_O1S1`g00BnS1a!sh$`O2O3S1bO2S1cO2S1dQ1Ug00I3S1eQ1Uf0g00?8S1fQ1<g02HgS1gQ1N!s`$S1hO2S1iO3i201bpB0120g00H7S1jQ1UQ1iO2Q!sn$Q!sg$Q!sb$g02JVS1k!s7$c!vX%Q1iO3e!sR'd!s5%g00RES1lg02K<S1m!vL&0RmS1n!u5$<Q1bO3O3S1og02KhS1p!sK$!sC$bO3O6!sy'oQ1iQ1UeO3g00:PS1qg00;]S1rg00<ep,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fc!|2$!td$!zW$!{Z%p,1mOGS1sg00>6S1t!tO:t0p,2t1p,2t2!t^0!sy12a3p,2a4p,2a5p,2a6p,2a7!u-Y2t3p,2t4p,2t5p,2t6OOp,1F!x2'!|&+!z'%!s22!s82Z!z='O1S1u!s/'vO1S1w!sA,O!}-$x!vN$g00@`S1yQ1UO1S1zp,1mg00ABS1{Q1rO1Q1\!|9$:O1S1|!{l-5!tO75!s+-!s%/!s>+_!tp/}!tb0!s9$~!s9420Q1aQ1|Q20!|M$21g00CaS22Q1m!tl'!t'%!}@%23O1S24!ty&23!s;%5Q1aQ!s<&~O1O2O3Q1\Q24Q!sA0}!sA'bO4S26!s:$7O1S27g00E9S28g00F;S29Q1UQ!s+@g00Fh!vv%2:g00GUS2;Q1U!xS%2Q2:O4S2<Q!s;'a5!s;&!s8+t2O2S2=!s{':!s?+s7!sf+>O4S2?!s@+gpO2S2@!t\1!s_-3!s_+A!s;%!#3=$!sO33s11!sP+BO4!tc-raO2S2C!ul7!t6,a7!uB3s1!t562s9!sN&O4S2D!uo,0O2S2E!u<<!vH'S2F!tA,3!t/7t4!sQ+G!t4%HO4Q1z!x%=!u;-6!u;4!tf$I!t`68!t5+JO4S2K!tO,!wW$L!uA<!tn,M!tG,2!uA8!x&,NO4S2OO4S2P!sp,!t7$Q!uIAs2!sj+R!t=,0!xp90!sR+SO4S2T!tX,1O2S2!t3=!{D,V!t3,4!uJ8!x8,WO4!wg%XO4!#5W7!#3n'wO1S2YO1S2!#5F+2S2[p,2fcQ!#4r$Q!#4m%O7Q1jg00HQS2\Q1AQ1|O1S2]O1S2^Q2;Q2]Q2!se$_!#<+$2^g00IMS2`Q1rQ1xO2Q2_O3d!sm%JOS2ag00JoS2bO2S2c!sZ$ag00KOS2dQ21O1Q2b!sW%Q2\g00LOg00LoS2eg0000S2fO2S2gO1S2h!tP$gg00M[S2iQ2eQ2fQ26Q27O4O2S2j!tc&hg00N;S2k!t/&jO3dg00NlS2lQ1U!#3t$P6S2mg00Q>S2nQ28!xy7?Q!~{,!~`&f!{;$oQ!~F'CQ!|2+!wQ'!vz;O2i211tpB0121!#>5$f0O5Q1TQ2fQ1MQ1NQ1DQ!#D{%8O1S2!zd$qO2S2r!sJ$!uh$1Qf0O3i221z!sr$2!v[$fQ2rO2!#@U&0?^S2sQ2q!sr$6O1!#D2%[CS2tQ1NQ2pg00bOQ1BO1S2u!#E{&CO2S2vg00c4S2w!t`$PO2S2x!sG'NO2!s1'PO2Q1RpB1000!s+%S2yg00ce!u:$GO2S2zQ1K!sS$FO2S2{!sa'GO2!s?'HO2S2|!sf'}!s/'~!sQ'FO2S30g00dMS31g00di!t,%f1O3pB0000i232Ha!v&$3S32Q30Q31!sf'HO2S33!tt+!sI$4f1!z`%eMS35g00f3S36!t='O2Q2{eS37O1S38Q2}g00kHS39g00g4S3:O1g00khS3;Q!s3&mDS3<Q2f!s3%bS3=!s3&126S3>g00ndS3?!sH'oOS3@g00onS3AQ3Ag010NS3Bg012ZS3CQ2fg0152S3D!x_$2O2S3Eg0165S3FQ!s<%2pO2O4g015US3GO7g017?Q!t3&Q3BO2S3Hg017af0f!y:%ag00^>S3I!|7&ag018Sf0f2O2Q3I!|5$19?!tB%f1O3O4S3Ji244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!w?&!zz$3Kf0i277__arith!sG$7i287__sat13!s7$8i29!s7&2!s7$9!s=':!s=&4!s7$:i2;4cstr!s4$;!#Gi&!{x$Q1hO3g00_YS3L!s9&2fg00]=S3MQ1rQ1s!~CM!#6L$f0O!w?$N!~KX3!}R'T!sw$Vp,2a0Q1WQ1[Q!#M:+]O1S3OQ!#La$3OO2O3S3PO2S3QO2S3R!sb$!#L\$!#Kn,=!sQ$S3SO2S3T!t9&0Q!#LH$3T!#LH5=Q!#LC$3Q!#LC%3T!#LC+3R!s5'lQ!#L9$0Q!#L4'3PO3O3S3UQ!#L/$0!tx$P!#L/,3UQ3T!#L/$Q1q!w2'!w/NQ1!uc$VO2!w0$S3WO4S3X!w6N!vp$!#H>@!#HD1!#HP45!wT&Y!#Gs'3Z!#H-33[!s95\!#HA%3\!x,%]Q!#H<'!#H#'1YO1S3^O1S3_!#Gg+!st$!#H&+!#=T$23O1S3`O1S3a!sQ-Z!sQ&3PO4S3bQ27!{63!vP&!s8%DQ!#D@+!#C}%!y0%!#C`%3cO4S3d!vz'S3e!#M^9!#>u/3f!#>u;Q!#>`'3]O2S3g!#>`&Q!#>[$2[O2Q3gO3dQ!#>F&Q2dQ3]!#>A/!#=z%Q!#=u'!u`$O4O2S3h!#=u&Q2k!s^%3h!su$!#=k%Q2mQ!#=a4!v4?o!v+&!yz2!u\;O2!#=R%!{X$!#=R&1Ug02M2S3ig00ZeS3j!#Ek&!}r3g02N:S3kg02NWS3lQ12Q1JO2S3m!v|%n!~%'S3o!#3?&!wW%2O2S3p!sx+Q3if0!t5'!s],!sZ03kQ3l!#\,$Q3pO2S3q!t<$!t9%rQ!t1%2fQ12!#?B%!sa1f0!sU+!t1,2!#3k&nO2Q3qg00`5S3s!#]G$aH!sr$uQ2vQ2xQ2yQ2zQ2~Q32Q34Q38Q2}Q39Q3:O1Q!#<&%Q!#;}%Q!#;x+0nS3t!#:f+@Q3A!s%$BQ3>!s=9C!y?$EQ3FQ3EO4Q3GO7S3u!sVCg013hS3vg014O!s9$!#<\$FO2Q1<O3S3w!ss&O7Q3HQ3J!#;H$!#;<$!#;3&!#`n'!wi$xQ2|O2f0!#;0$!#:f$!#:r-!#:g$!#:_%2O2!#6C+r!w'$eQ3iQ3p!xI&g02OW!s5,O6Q3jg01;nS3yO6Q1lg02PbS3zQ!z3'3S3{g02QN!s8+!t1-{Q3n!#7N2!~V&!{Y9!#6U<!s22X!s>4!s%/!#Y_-3|!#6?4!#X$43~!#6R&~O2O3S40g02RXQ3z!#6%+3YO1!#5v,}!#6I02!sA-|!#6d3ZO1S4!sd'4!sD$O4S42!#6T/!#5t%!#34$PQ!#P<+TQ!#O5+!#Nr%!{w%2WO4S4!sq$4O4S45O4S46!#N^:XQ2YO1S47!um+48O2S49!#6bE40O2S4:!#6b13fO2Q4:!#6b240!#6b@!un$O4O2S4;!#6b-!s^$4;!#6b>!vBKoQ!#Qi&!#6b%!u\;!#6b+{Q3n!#6b$!zj'!vi&!sa9!zj:5!s5F!s;+;!wN'<O1S4=!zU3!s$3S4>!ze&4>!ze%?g00WPS4@g00X<S4A!z2&!#>3-!s~$!zh91:!sA%S4B!#`:%3^O1S4C!yO,!#@,&S4DQ1aQ4CQ4D!sY%EO4S4F!{$&!vI&2a!#RK$XnS4GQ1<Q3TQ3pO3S4H!#V0<!s2/u!un9IO2S4J!#>l5!{3/KO2S4Ln010!s#$20000S4M!{DG?O2S4N!{D249O2Q4N!{D4?!{DBF!{D+O!{D0?O1Q4O!#Ur$Y[S4P!{F0!v`%f0!#Tz<<1y!zj$<S4Q!w0%Q!w',jO3g00[JS4RQ1<Q49Q1nQ4C!s2$EO3O3Q!s?,!vd$27O2S4SO3!vO-101Q4Mg00[oS4TQ4HQ48Q4IQ4KQ27!xj$E!#UR%!wX%U!s4'KO2O9O4Q4H!tg$jQ2af0O2S4V!vV&4Hf0O3S4W!s3$WQ!#M:-!yR/f1Q4JQ!x43!#La:i2=3KalpB112=f1!t:+Q3IO3!tj&12!wK&fQ12Q3qO3S4XdS4YQ4X!#?w%3q!#?w%2ag00_<S4Z!#@V&TO2S4[!uB%\!s}$!#?}$f1Q12f0!#Ox%aQ4ZQ4[!#=&$4]!tM%!#O~$4[!t&+Q4Zf0!sJ&^!sr/0Q3SQ3sQ3Sg02SD!#N-$!#@f`Q!#@a]D!s2$OO2S4_!#?w%!s^A4_Q3vQ!#@LO3!|%$KQ3OQ1HO2!#@QK3O2S4`!w=/3S!vq&a!w=%2f!w7$0!w:,1!x,%b!y+&eQ2ff2f1O3S4c!#[E%4d!s>&1!ze%e!sd,2f1O2S4f!sd$S4g!sX%Q4g!sX&3f2O3S4h!s>%g019^!t@%f1n20!{,'1!{-$000i2>1m!xf$>i2?1n!s1$?S4i!u/&4d!{4$>!s+$?S4j!y4%!#Xm$S4k!{1&!ul%3S4lg02c>S4m!|^44J!|E9S4nQ28Q!#vfQ!#6z&?Q1=!w7&oO2S4pQ3V!#3X&sQ1J!sB&qO2S4rQ3TQ3np!#w0~!u]>s!#Ke$!#VC%U!vX$nQ4!#?4:!s+%KQ!#l}+!#lb%Q4rO2Q2NO4S4tO4Q!#l52RQ2oQ2SO4Q2UQ!#Bl$u!#?^+J!#ZN?0!#M&&J!#3,&!tpR3N!th&v!th%44!tIK2!v=,2!v=[o!tK&w!tKS0Q1j!t=%O2!yq'JO2S4xg02dBS4y!#Jl$1O6Q4qg02eUQ1JO1S4zO6Q4pg02f6S4{!xK$!sL$!u5+4sO3eS4|g02TPS4}Q12!{<$!zK8!#6d@p-0!s%+!}+$!#6s0g00lfS4~Q2ff1O2S50!#Pe+0n@S51!#638!#7A7g011RS52!sB7f3O6!#7x:!sX:4O6S53!#8U;!#8lZg013ES54!zl$6O2S55!#R_&56!tZ;5O6S57O7!sF;6O6S58O7O7O7S59Q1yQ3A!#:b=uQ56O7O8!#9]:i2@4__x1!z$$@i2A4__p!s4%Ai2B4__p!#Il$Bi2C4__p!zR%Ci2D4__p4!s4$DS5:!xn310f1Q10f2!$6$-f0O2f3O2f4!$16&0Q3!#n~%!y,%;O2!#l~,@!s+$A!s+$B!s+$C!s+$DS5<f0Q1SQ1LQ1IQ1>Q1JfCO6!#;_Fg02gCS5=g02UgS5>!#A$&!#@T$!|s$2O3S5?!#:w%3mQ2bO3S5@O2g02V@S5Ap-0Q5>g02W:S5BQ5?Q5@f0!sp'2Q1JO3S5CQ5Cg01Me!sU$CO2S5DO9i2E5lemm!#o|$ES5Eg02WkQ3mO1S5FQ5>Q5@!v2$!#8p%5GO2Q!tB'Q5BQ5@Q5Gf0Q!t/$Q5DO9!sq'Hg02YI!#]S'5I!}kM!w~&2fg00fTS5JQ3:g00g`S5Kg00hLS5L!#oc$kIS5M!s1%l2!s-&S!#tx%S5Ng00i5S5O!sq%i^S5Pg00j=S5Q!#Mt%!sB$Q5QO2S5RO3g00j\S5SO2S5TQ!tG$Q5T!#3H&O3O3!#3L-HS5U!|r$!#CL$f1Q!s6%!#3b$!vN$Vf2!sE'O4O4!#Co'!#3kO!#D-F!~;%23O2S5W!#D-&53O7!}N+!tAQ57!s@<8!#4NQ!#3i<7O6S5X!#3i<8O6!#3f$!u;'g02Yi!vAU55!#a+/!#a%ESHS5YQ!#5},ZO7S5[O8!#4n<!#4f&F4__x!#4X$F!#4l$!#4d$!#4\$!#4T$i2G4__p5!s4$G!{b8Q10Q5;f!#4I$f4Q10f5!#4o%5;f6O2f7!#4h%5>Q11f2!#MJ0f2O3S5\O2S5]!#|k-!#4{,F!#5%:!s+$G!#5+2KQ1N!#{o$5^!s1$JfBfCO9!#5?F!$#>%ZMQ5C!tq'MQ4o!#xN$5_!#5>%`g02ZgQ!#GP%MQ1=!sG&aQ2tQ1=!#ZV&!$9K$5b!#N+b!#MmJ5bO2!yR+!#M;:1Q12!sP$!#M'K4S5!#WH$fQ5aQ3SO3S5d!#Q8%5aQ!#E1%f!#Q5$3S5eQ5`!#S<$!#D9&!sb'!sF%f!#Em&=!sb+Q1Mf0!vc$!sJ&g!sa%f0Q4og00VoQ1=O1S5hO!{#%=Q3Sf0O6i2H1H!tx$Hf0O1O3O;!#:r%=!s<%!s2-!s8+!sf$!#NB%HQ2bO3Q!#T`9Q4\!sF$!t\&!#TF2]!sc%!#T;5^!s]/0Q3SQ!#Pg-a!s^%!#P\2b!s=$g01[WS5iQ4cO1!#PQ%5jQ5iQ4eO!#W,'f!#<Q%k!#PA%5k!sH$h!sY'g01\0!#P:>!tj$<i2I1x!s1$IS5l!t`&5j!x,$<!s+$IS5mQ4!t+%lO1!#cG4L!#cG\X!#`435Q4<O1S5n!#`96!s$/S5o!#c5%5oO!yI$pQ4@Q!#c''4!#jm,!st$2O3Q!#bh$!#b`/!$N5%S5q!#b`%5q!su%rO4S5s!#b`5!#^V$!#LH$3pO3S5tQ!#au5!ug/v!t1%uO1S5v!u8,wO2S5x!#b215y!#b2E5pO2S5z!#b22LO2Q5z!#b225p!#b2@!u\$O4O2S5{!#b2-!s^$5{O3dQ4PQ!#aM0!uu&j!#a1+L!#aJ+5r!#aJ-LQ!#a?55yQ4TQ5tQ4KQ4IQ5w!#a:%5rQ!#a/'5w!#a/%5t!{Y$!#`}&5tf0O3S5|!s3$|!#`}A!w#3!#`}<J2K!#9n$J!#`|'5t!#Zv$!~}<ZQ1Jf0O2S5}!#`O@!#Eq'~!sx&iQ4jf0!s>%f1O3S6!#G4'!sQ$3S61Q!#Yp'4nQ4sQ4|Q!#Q%_Q5:Q!#I~6J!#I~HQ5=Q5EQ5FQ5HQ!#GPNQ!#R=4Q!#R-+!#Cy;!#AbA5Y!#{h,62!#DpB!#Ob,!#AXF!#AJ:!uN35e!#Ns&f3!#A/+4O2f5!#A/$S63Q!#@k;!#@e5!we56fJO7!wgG!$=E$!w\:2w!#@X&!#>C%4oO2Q3K!#>Q&_!#PW,000f2Q37O1!#Lb8!x;U!wfOg01m1S64!sM9ZQ5XO7!x/^B!#FK95eQ63g01cIS65Q5\f7!v01!w}A!#Ed'5`!x-37fKO8!x--:!x-5i2K!$=u%!u:%K!x?&!#@\&!u\%H!s21012J!#4W+!#@V?5}!#@V=5~!sc%5lQ5mQ60Q5iQ61!#>&55x!$&7P!#>0-!$&-7XQ3`O1O1S66!#=w367!s958!#>2%68O2O3S69Q22g00DMS6:!$%H,^!$&'-!sn$!#zA+!$9>-!tD$!sA&!$?j%6!sa%!s4,!t7%;O4S6<!$9^5!s+6<!$=e0?!#J0&!$K?%S6=!$Qp%Q2=Q2>O4Q2@Q3W!$B2$3cO4S6>Q1zQ45O4S6?!$&P7XQ!#?/+O2S6@!#>sE69O2S6A!#>s15xO2Q6A!#>s269!#>s@!v'$O4O2S6B!#>s-!s^$6B!$:%D!vW9o!v7@!v4'!v1$!uj;!$&S'1lQ6:p!$CG06;O3S6CO3Q6=g00T6S6D!sI&[!sC$!$:e+1:>S6EQ3j!$E~%6;O2S6FO!$:i4!xL,S6G!$:T'6H!$9x%!$:I-6Ef0Q!sk$!sP,!$:{0?Q12!sH$O2Q6H!$9X%6G!#i@+?Q3q!sG&S6Ig00U@!sY+!$54&6I!t-$!$FR&6EQ3p!tE,eQ3jQ!$63%Q6:Q3jQ6CO3S6JQ6D!ug$!v&&!su+JQ6G!$6'2!zX&!wM9!~rC!#GG1O!~C/K!~V5L!~V'L!}E%MQ22Q!~Q09!~Q0K!#Ig+!}q%N!}q0!|n%!zF<!$\S%!w<%!zN%IQ2JO4S6OQ2LQ2O!#nP+S6P!$\c<XQ5!$,J-2S6Q!#sV96R!}a1MO2S6S!}a26@O2Q6S!}a4M!}aBN!}a+T!}a0MO1Q6T!}a?!vGEo!v?0!v<3!}a'Q!}aB!yw$f0O5!#Fp+6R!#y?V!#y%$!#xk&!|A,4o!#7%0UQ6G!#y#v!xO=V!#y#7!u\%!#5nD!zN%U!#9/CW!wv3!zp%!#yQ&!#y2,!wZ<!#y2<!t{/!t8<v!xlM!#xy>!t:Hw!t:S0!#\i3!wIR!yg'f0!yf/!w]BQ1zQ!#3,'!v+Ej!td%O2Q4oQ5hO6Q4xQ!#zR0Q!#zH%Q!#zC46RQ6VO3eg02hUg01]iS6X!#z}$6Y!#PJ47g01^IQ1eg01_4S6ZQ6XQ4qO1S6[Q6Y!$-R&g01_SS6\Q12Q4qO2S6]Q!s4%1JO2S6^O3g01`0Q6Z!vx&6ZO1Q1@!se%O1Q6ZQ6Zg01`!xP%fQ1@f1!sI$!#`G$!sZ%!$/J$g01a2!#]S$!v5&<!s+$IQ6[Q6]g01aUS6_Q2f!t>&2fQ6XQ2ff!#]m$IQ1@!s:$\!#vA%!s<%S6`g01b:S6a!vb$q!$8p&qO2O<Q6YQ6^Q!s}C6`Q6aQ1J!s%$!$7k$JO2O<O<!#N8$g01bgS6b!v:'Q6!#j-$K!vK,!#d|&6^Q1JO3!#w|$5G!s<-2O3!#>?$^!s8$b!w='!ss0!s7$!sZ&]Q4q!sp'11!uQ$2!sD/!sx,]!uO$!#Tb;!um&!#a?%!#s`$KQ5!#fk$!#t4$P!s%-Q!#=6$d!#:~&e!sQ'M!s+$N!sZ&6dO2S6fO3Q5RO3O3Q5SO2S6g!t04!s]'6eO3!s:&6f!s[1h!s[&!sd+6h!#uP-!#uT-!#u?%5V!#uJ13O2f4!s2&4O2!#uIF!#QD9!#u`Zvg016\!tk$WQ3EO3S6i!#rUG!#XF$!sS+O7!tQX6i!#sp062!#tm-!uz~!uz0Q!#xQ+!ujA!$+@$5!#H3'jQ5Y!sc,!uzZ5W!#vlM!tA%!sS+!vLG!#{kb1]!#r++58!t>-!y6Gj!tw'8!#XwIFi2L4__x!#6m$Li2M4__x!$-+$M!s+$A!~|3!#4:-2s!#x$%S6k!#3~&f0Q6k!#4C,6k!#4C$5e!#48$!se,f3!sZ+2f3!sY,f3!#4u,!t/%3!$/+&!$/%$5O2f6!sH+3f4O3!#ZQ1!#yC6L!s+$M!#Zi$f0Q!#xx'7f5f6f8fN!#ZN/K!#ZT,Ki2N!#ZH%!#Z8$Ni2O3z!$qt%Oi2P3H!s3&Pi2Q3z!$q}%Qi2R3H!s3&R!s+$;O4!#`;:g01cc!$yg&Q5i!#;y&P!#g@%l!#rg%f!sJ$?g01dDQ1Pg01da!$zF'6mO2Q1Q!#<2$!#rr%e>!s|+!#:0%!sP$nQ1S!sJ,e!sJ0P!wJ&0!s4'QO!#ax$Q!s?$!#^b&g01fL!s_+6l!#9r&m!u%$!sJ+g2!sJ51QQ1N!sJ/Xg01h4!u?,oeQ6of4Q1jQ35Q!$z;%P!y\%neO1Q1Sf1Q31Q30f9f0f1O2i2S1!$2N$SQ30Q33!x[$Sf:!#c\6Q!#cYVg01i@!#5~82O6!#h\M!$9@<!#6AF5!#4A+!#iJmg01id!#yQ%63Q!$9+%!}b$!xb-!#iEX@fT!#iE6i2T2z!${\$Ti2U2H!$$-$U!tK&6cO2ei2V2H!uO%Vi2W2H!|x%Wi2X2H!|j%Xi2Y2H1!s2$Y!sh%!s+$!#dj$!#o<:cQ!$$a15iQ5eO1!s-$`O1!uB$!$$^&5iQ5fO1!#Jj/5iQ5gO!$=^$!$$E$Q!$$;3!tV%f8O1O:O6OBi2Z3sfE!s=$ZOB!s-$!#fg;n0112001!#v?$f0O1!sJ-0!sd&!$%'A!sj:=!sj'!sl&!tZ'ZQ1h!u-,!s;'i2[2R!s_%[i2\2A!s>%\o").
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
