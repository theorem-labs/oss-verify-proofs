(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import StrFun.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_memchr () := KReplay.lz_vm "#$[zI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!tm>Z01C!uV@;bv_unsignedC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1P8F_memchr!su&3NOB!t4~!t4&7A_bound!vR<3ad!sC=6of_natC!wR19Datatypes6length!t'=pow!wX@2!x:>t!te=moduloC!y978eq_ind_rC9!vzq6Common8PropExec6v_addi!yiA7Z_to_bv!v@=sub!siA9bv_!zR%!|FG1K!}yD!{lBD!u%&_obligation_1!}D82eq!~n/!s@21!uj<7add_0!whu3Lib4StepD!}|'_!uB'addC4ELinuxProcessSemantics5Riscv3Sem5alu64K!sN@5Instr5aluop01!szA7Prelude4sext!zM~!zM$8alu!zO%!vtv8StepFast;sf_evt_step!t7w5Image5psegs!t-s!#5s,;!s,%_post!u=xFrame3mkRK!#69;option02!y/~!y/$7seg_rom!{>Hinstr08!v2w6MState2MSK!|DItree02!sSO1!w4D!#4w2!sH50!~2;?!s<2>!tO$!sE+:fetch_word!t2<4bool!#613!sF32!tPZ8is_ecall!tN=prod00I!xxM!tz>!sr$!#5XBDecodeC:d!s-$_any!#4M~t8sf_congTK!vaY>machine_result01I!snY=!sn'state00!}2N5!sRG;branch_cond!#9|J6bv_eqb!wF~!wF,1!#<[D2w0!#?n@6!#=M%!t~~t<sf_!vi&pc!#?uwExec3evt!~RB!#Ac<3eqb!#Fg76!#Fg$!u+w7ZBridgeBinr64!#M&'_lit!t=~e6zr!t1$!v%24Znat5Nat2Z9is_nonnegC4!sK&9micromega9SatDivModCZ_mod!sP&!sW'!w#;>pow_po!t#'!#Fh74True!#Q/=:pow!sf&!xW=list02I!u/5:ZM!s1';!t#%!vw$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!#=K<!sF%!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKin!#?==uni!t\?4kind!wX8!t|35!sJF3!sJF4K!ulL!te77EnvRing5PExpr!{BF3Op2!u38!sp27!sIE!zK>!w,$1!t[I3!t8E4!x^<8B!v<&!sH6!|S-CZ!sT$Checker_sound!sXA=!sX0!sR6!{C&4fi!#[y=6eqb_eq!#=UEnd!sKEnot!#>lF1!#KZ}6ret!#>?zStep@!#W,&lit_self!#OZ~Exec9b_addsext!#EPM4!tds4Spec6StrFun:!#Sx%res!#@\+7Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=impl!#IhJ<MemImageType7Segment00!tp?@r!uS,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;'!#KzF5bvmapI!#UYM0!u+E<eq!u[O8symmetry!t$IS!sT%ic!#lJ~!#lJ$8res_none!#:1H1!#LO{8evt_d!tW$!#<&/!#g3&x0!#gg:x00!#_f|5munch!#`n}ivl!u4~wmono!t-w3Mem7mem_inv!t-{8bytes_at!y%83a!#W^$!sA7no!#rW<7eqb_neq!|j~!|j&!#gH&tail!#A?<to!#uu$!}54;Zify!~t&;rew_iff_rev!#I:;3nat!#Po=3max!t5B5mkrel!vr87iff_sym!#S`=7inj_iff!t3Eapp!sK68ZifyInst@!#y%$_!v9%_eq!uJ<8max_spec!~z9or!v->7div_mo!#zu=mu!w~=3di!#w8<=mod_pos!#{~$!ww<:comparison!#dT=!sL/2!{q8!#VY$!#7Bw9LiaTuning9zify!#7H%!x%4!#N{27!wV85Fals!#<N/!ua27nat_i!#KH7!yX/7!{t&!#:RC!#W,%4!#M_=3Pol!#No-!$#G5!#QdF6!#=A~!#=A'adable!v<+5Lists4List9nth_erro!#{Xw3Arr<!t0+_l!$'T25Peano2lt!tK{9u8ro_read!#9cz2wa!#51=6inj_l!#b5>8inj_succ!#q0Y=ov!uV$_bytes!#~SIzext!#R|@:bv_extract!{J>N!#lo<!u,36BvBase@le!tx%_to_wor!w^|3zxb!t&{Azext!v='!uE$!t8w!#m@/load_goal!#S[M6!sRHmsiz!#8Sy!u8+?sf_install!u@$I!#YkC4cor!#tkC!sO,!#t6I9bvmap_set!ue~st7sf_refl!#:N;3fs!$:7<3s!#ph~ge5zr_bv!#>uG3!#CY79False_!#`5/N!#@W'Nat1N2le!u9~e:zr_mod_any!#<-~!#<-$5NOB_S!uEs!$=%6ndi!#DI;4la!y,y!#bf%A!#vh-_wrap!$9CM:!v<~!v<$!$8p$n!$8pt!wM6sltu!#I5<b2z!sC=ltb!#kBD3!|$~e:!u6%_b2z!x-N5!x-~!x-,sltu!#:]M:!vF~e;zr_lan!$#>$!#3I~!su$!#hP&mid!#Vw8iff!#cH>Mtrans_co_eq_inv_impl!#hh=!#d[4ff_Tran!$H8$!ug~!ug&Ab2z_word_zero_iff!#Wo<ltb_g!#P'F9K!#T[:2!vt86eq_sym!y]~e<zb!y]%mask!#U,@neg!$R,15!#Wd$PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#vq?!$$x/!#xdE5!u8<9add_assoc!$81S2!#@w;4neg!$2~85proj1!#Qf'4Bool!s'$=negb_true!#[w/!sG,>!sG$f!#@/$ff".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.  (* [comment removed for export] *)
Open Scope bv_scope.

Definition memchr_entry := 0x27d8c%Z.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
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
  (* [comment removed for export] *)
  Notation ST pc x5 x10 x12 x13 x14 x15 x16 x17 :=
    (MS (mkR ra sp gp tp x5 t1 t2 s0 s1 x10 (Z_to_bv 64 c) x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m (seg_rom psegs)).
  Notation CMAGIC := 72340172838076672%Z.      (* [comment removed for export] *)
  Notation HIGHS := 9259542123273814144%Z.     (* [comment removed for export] *)
  Notation ONES := 72340172838076673%Z.       (* [comment removed for export] *)

  (* [comment removed for export] *)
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

  (* [comment removed for export] *)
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

  (* [comment removed for export] *)
  Lemma memchr_tail : forall (k : nat) (i : Z) (x5 x12 x14 x15 x16 x17 : word),
    Z.to_nat (n - i) = k -> (0 <= i < n)%Z -> NOB i ->
    evt psegs POST (ST 0x27e2c x5 (Z_to_bv 64 (A + i)) x12 (Z_to_bv 64 (n - i)) x14 x15 x16 x17).
  Proof.
    induction k as [|k IH]; intros i x5 x12 x14 x15 x16 x17 Hk Hi HN; pose proof A_bound as AB; [lia|].
    destruct (readable i Hi HN) as [b Hn]. pose proof (nth_error_lt _ _ _ Hn).
    pose proof (u8ro_read psegs m A buf i b _ BUF Hn ltac:(lia) eq_refl) as RD.
    zstep. zstep. if_cases K; zify_cond K.
    - (* [comment removed for export] *) zstep. rewrite <- (res_found i b Hi HN Hn K). finish.
    - zstep. zstep. zstep. if_cases K0; zify_cond K0.
      + replace (n - i + -1)%Z with (n - (i + 1))%Z by lia. replace (A + i + 1)%Z with (A + (i + 1))%Z by lia.
        apply (IH (i + 1)%Z); try lia. eapply NOB_S; eauto; lia.
      + (* [comment removed for export] *) zstep. zstep. rewrite <- res_none at 1. { finish. }
        replace n with (i + 1)%Z by lia. eapply NOB_S; eauto; lia.
  Qed.

  (* [comment removed for export] *)
  Lemma memchr_tail_entry : forall (i : Z) (x5 x13 x14 x15 x16 x17 : word),
    (0 <= i <= n)%Z -> NOB i ->
    evt psegs POST (ST 0x27e24 x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 x15 x16 x17).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_memchr ()) [] "#&#Qp%1p%2p%3p%4p%5p%6p'2g0000S10g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16!s2%7O1S18O1S19O1S1:Q!s%1g002YS1;g0034S1<g003PS1=f6O2Q1<f6g003nS1>Q19p,2a2O2S1?O2O2g004XS1@f7O1g006>Q1;Q1<Q1=Q!sT+0O2S1AO2S1B!sD%g007hS1CQ1Ag008ES1Dg008eQ11Q12Q!u''Ep,3bufO2S1FO1S1G!t=$9Eg009bS1H!uk$!uc&IQ1HQ!uX%JO2S1KO2S1L!t=$!t^+?O2S1Mg00:@S1NQ1?Q1KO2O2!sI+g00:\!u-,1O2S1OQ!t7&3!t,$O1S1PO1S1QO2S1RO2S1SQ1NQ1RQ1QO!v6$TO2!v8&;<S1U!v}%;ZS1Vg00=AS1WQ19g00=gS1XQ1?f9O2S1YO2S1Zg00>D!uz$!x>&>lS1[!u\+\O1S1]O1S1^g00?QS1_Q1^!u0%@4S1`!s4%O2O3S1aO2S1bO2!tO%@gS1cQ1:f0Q!tO$Q!tJ%:!u&%dO3i201bpB0120S1eQ!u/$!sQ'CQ1YQ1b!vK%!sB%0!s9$0Q!s{$!sN%f!xW$fQ!st%11z!st$1g00AAS1g!sN$ZO2!sY'ZQ1ZO3e!t+'=!vQ$A[S1hQ1YO1O6!tL->!s/$!sc$b!v{&B<S1i!tf+6g00CjS1jg00DRS1kQ!vk$E>S1l!v3$9Q1aO3S1mO3S1ng00EiS1o!tT$^!sA$O6!tg'n!s<$:eO3g00GRS1pg00I;S1qg00J[S1rp,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fc!|?$!z<$!|w$!{i%p,1mOGS1sg00LBS1t!tO7f9p,2t1p,2t2!t[,!vc-A!x\'u!s;'!z~$vQ1df8f7f6f5f4!u3Y2t3p,2t4p,2t5p,2t6OOp,1F!t7'!|Q+[!s/4!s2%!s%25O1!s$1S1w!s/'x!s>-2S1y!vU$g00M`S1zQ1:O1S1{p,1mg00NBS1|Q1qO1Q1_!|f$7O1S1}!t`$[!t]7[!t`-!#6[-!}+$~!tP$20!tf-2!tw2O1S22Q1`Q1}Q22!}@$23g00OjS24Q1k!tV'!t,%!~6%25O1S26!tc'\O1S27O1Q1`Q!s<%!t3$2O3Q1_!s8&!t^$28!sI&28!t7%!{K$4S2:!sI$!s|$;g00PVS2<g00R4S2=Q1:Q!s+@g00Ra!vf%2>g00SNS2?Q1:!xE%2Q2>O4S2@Q!s;$f6O2S2A!s;$Q!sM+2O2S2B!s{'>!s?+s7!sf+C!sV-gpO2S2D!tY1!s\-3!s\&!s8%Q1vO2!sL43s11!sM&O4S2E!t,-raO2S2F!uf7!se&f4!t00!|G$O2S2G!t[69!u9+H!sV'f9O2S2I!u6<5!sY+J!u9'dO2S2K!sR5t!tX'S2LO4O4O4Q1{!wv=!u6'!t0,M!tE,0O2S2N!t^68!sT+O!w|/!wL$P!u<<!th,QQ!u18!wm'S2R!u/$!s`+!t#$S!u6>p,2s2!sd+T!vC'u!xV90!sP+U!u5/!wx$V!t-<!zy,W!vS&7O2S2X!u?6!vl,Y!wJ%O4S2Z!#4~7!#32$xO1S2[!~_,\O2S2]p,2fcQ!#4:$Q!#45%O7Q1gg00T0S2^Q11Q1}O1S2_O1S2`Q2?Q2_Q23O2S2a!#;p$2`g00TRS2bQ1qQ1yO2Q2aO3d!sm%UTS2cg00V4S2!yi$e!sZ$!s9$TS2fQ23O1Q2d!sW%Q2^g00WTg00X4S2gQ1!y9$hO1S2i!tK$hg00X`S2jQ!sD$Q2:Q2;O4O2S2k!t^&ig00Y@S2l!t&&kO3dg00Z1S2mQ!#D|&[WS2ng00\_S2oQ2<!{$=!s+%@Q2X!}7&BQ!~z%DQ2EO4S2pQ!}q3MQ2GQ2HO4S2q!x9&:O2S2r!sG'!|t&f!uT$sQ!|XK!#4t&NQ!{~%!{q+Q!zO'!#Ao,;O2O2S2tO2S2uQ!{X'!{K2T!s_1CQ1A!s_%O2Q!z{%!zn+!zS'8O2S2vQ!z8'S2wO4!z8$!yf;O2i221tpB0122Q1jQ1kQ1dQ1mO3Q1df0O5Q1p!yR$sQ!{'&!sq9Q1_Q!#;`53!s59!#;K-!#;H4x!#;H&x!#:7$yg00]fg00^RQ29!#:e&=!#;$&!#F0$2z!#;c%27O1S2{!tY$~O1S2|!sO${Q2|!sO%}O4S2~Q2;!yq$!uK&c!z9%_DS30!w5$d!w>'=O2S31O3S32!}w7!uO/w!u:+33!s1,4O2S35!#@[5!~S-36O2S37n010!s#$20000S38!~d<Q!~O,yO2S39!~O'Q!~J%2]O2Q39O3dQ!~5'Q2fQ2y!~00!}n&Q!}i,~!}i'3:!}i'Q2l!s^%3:!}d%`1!z3$nQ!}T6!}#/qQ!|d0u!|Z1!zY&f0!zX=31y!zX$3!wf%Q!wa'g00aWS3;O3g00b<S3<Q19Q2]Q1lQ2{!s2$}O3O3Q!s?,!wC$2;O2O3!w'-101Q38g00baQ32Q2\Q34Q36!y2${Q2}Q1!v4$34O2!s1'6O2O9O4!sU$c!vc$cf0!vI&c!tp&2tQ31O3f0O!u0%!sA-!~d/=!~%$!sP'g00dKS3=!||'!#5MFr!#5M7Q!#@=;v!sV&!#5X$!#3;%!{G$>!wo-!#4]3>O2O2S3?O2S3@!#5hKI!#5h<3@!#5KN>!#5K@;O2!#5H'!#5E&cQ1:f1Q35Q!|c3!z+:3i241KpB1124f1!wy<<!wy+S3Ag00ehS3BO3!y3&1=!#QW%0!#Wi'Q31O2S3CO3S3DdS3EQ3D!#Ra%3C!#Ra%2cg00fHS3F!#Qb&!t@-!w;$G!wG%Hf0O2S3IQ3BO3!#R~$f1Q1=f0!#Q6$2cQ!sj+3?O2!#4k%J!sV$g00feS3K!tI$H!tI+Q3Ff!u0%S3L!t#/0Q3Gg00gA!s-%i!s6&jSQ1FO1S3M!#Xh&GO2S3Ng00k8Q1OQ1QO2S3O!sD'OO2!s1'QO2Q1SpB1000!s+%S3Pg00kiQ1IQ1JO2S3QQ1N!sS$I!s^,JO2!s<'KO2!sf1R!sK'IO2S3Sg00lQS3Tg00lm!s|%f1!uI$000i252Ha!uU$5S3UQ3SQ3T!sf'!t$/!sF$Vp-0!s%+!vM$0g00mQg00n1S3Wg00n]g00oIS3X!sC$102S3Y!s1&[S3ZQ!s%$g011:S3[!#87$\O1O2Q!sX$Q!sS$Q3\O2!s1'[O2O3O3g011YO2g012ES3]Q3WO1!s<$2eS3^!s5$g013E!t:%3cS3_Q10f2O2f1g014AQ10O1O4S3`g014_S3a!s8$g015=S3bg015aS3c!s;'6LS3dg016kS3eQ3eg017KS3fg017kS3gQ!sQ&Q3dQ!sG$Q!sB$8OS3h!sB7f4O6S3iQ!s`9Q!s[:5O6!sX<!soP6O6g0193S3j!u0:9WS3k!v\%:BS3l!xN$4O2S3mg01:eS3ng01;L!sI%;oS3o!sI$!zT$9O3S3pO4g01<RS3qO7O7!tY;7O6O7!sG$1zQ3eO1Q3b!uXP!u88Q!u3$Q!tc&!}r$rg01=2S3sQ!uD&!#Uw%2S3tO4Q3qO7!ssBtQ3sQ3m!sS&!u$/!tiWrQ3sg01=YS3u!s7$mQ3tO3S3v!t\IvQ3nQ3p!t\+O8O8g01><!s[,fO2S3wg01>^f0f2!#<{$Q3B!#<|&g01?Pf!{}$Q3BO!{H$@<!vQ%f1O3O4S3xi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x2!s4$:i2;4__p!sB%;i2<4__p!sB%<i2=4__p!#6[$=i2>4__p4!s4$>!#3o4Q1;f2Q1;f3!#hS$f4Q1Nf0!#hA%f5!#;W%!#hI&f2O2S3yQ1<f2f1!sA0Q1Xf2f3O2S3z!#6E$3z!sm&!#6G-pB1129!s+$:!s+$;!s+$<!s+$=!s+$>f0Q1TQ1MQ1LQ1BfDQ1?f;f=O8i2?7__arith!vC$?i2@7__sat18!s7$@i2A!s7&9!s7$Ai2B!s7%20!s7$Bi2C4cstr!s4$C!#;5${!#:t-3G!{O&|!x:$!vF+!#:d+1!#;d$}!sF&cQ10!v,$3S3~!#8}%4!#hA$0!sR$3S4!#>#'F!vW%S4!y@%S43!sX%Q4!sp'3f2O3S44!s>%g01@[!t@%f1n20!#?I&12!s-%0i2D1m!xM$Di2E1n!s1$E!u+&4!w6%D!s+$Ef0!#>%%AO2S45!z[&S4!#gy$0Q!s9$O3S47!#jv&VQ3;Q!#kd%Q!#k_&3!#;-$120S48!#kH3=!#kH&48Q!#jl$31!#@;%:Q31!sd$e!sV,3C!#kx'i!sc+6!#P/%3;Q1mO3S49Q1o!s4$!#i{149Q31!#i{$!#PM,!#DY:!s+%!#aI&?O2S4:!#FVP3>!#FV6BO2S4;!sL'!#FV6CO2S4<!z'$4=!#FV'S4>!#^uG>!#[/&4?!#Fc74=!#Fc%S4@!#FfGC!#Ff@@O2S4AQ2YO4S4B!#Fl,35!#T@M!#T:,25O1S4CO!#T/24D!#T/%4DO!{[$EQ!#hL'!#gg$4CO1S4F!#T0%4FO2O3Q2z!#gg$4G!#Sb&!u6$!vl/!v#>3!}5$H!us$S4IQ2VQ!u[0!#SE4!#Sj+O2S4J!#S1E4EO2S4KO!#S1035O2Q4K!#S124E!#S1@!u]$O4O2S4LO!#S1,!s^$4L!su$!#]j%!#S29!s+5@Q4A!{aH4?!{S2!{1$M!sJ'!{S7DO2S4NO2S4OO2S4P!{V-Q!{VB!}F&S4R!{O9P!{O+S!xN7s!{8;AO2S4T!{8&U!x[-!x<;O!#<<$2!#3h$!#]5$!#5i%p,2ra!#5k0g01A;S4VQ19f0g01A`S4WQ19g01B!xx$XO3g01BjS4Y!#lX$!#6A'!#zD&!#}d%raO2S4Z!s9$!#58$V!vw$fQ!sw$!z[-4O1!#3V$[O3Q!s}31!t|%!ty&:!sr/f0Q!sY80!#7T%!s>,!#7[&!s8+!sZ/!#7i&4ZO2g01DL!s@'6Q1CQ4Z!#QY%hQ4Z!s;$3<!uW'!#7y%\g01F6!s8&!#7}2!uk$4\Q4XO3S4]!tQ-!#8:7!yn/!y0/!~<&!x_&S4^!xb>!#4t3!#4w-[Q1P!#4l4_!#4l&_!#4l$`g01G`!#am3Q!#uj14!#v2-!x6&3!#~6$4a!#5$%!ty'!un'!#3zF`O2S4b!#3z14JO2Q4b!#3z3`!#3zAa!#3z'c!#3z/`O1Q4c!#3zZT!#3zHR!#3z1DO2S4d!sJ'!#3z6E!{r%eO2S4f!#3w,g!#3wB!#5\$S4h!#3w8f!#3w'i!ym3!sK&WQ4;!#3_%jO4S4kO4S4lO4S4m!#bT@!#3g&!{D-!#3n$c!#Or$HLQ1AQ1RQ1?!$3$%4S4nQ1=O3g01J3S4oQ2op-!#H#%!s2%i2F2mspB112F!w|$!sG,O1S4pg01JnS4q!s?%!sH%O1g01KU!#J8'g01L3S4rO4S4sO4S4tQ3=!|2%4oQ3^g01LQS4uO1!tN5!tH%!#G'&vQ1cQ3^Q4u!|?%wQ!tH'!sZ5Q4pQ4tO4S4xQ3=g01MPS4y!sd'Q4v!s{'zQ4q!s=-Q4wQ4xO4S4{g01N=S4|Q4zQ!s4$O3S4}!sR0xQ4}!tP=t!sD+Q4sg01Oj!s1$rg01P[O3!yk%O3Q3=O4Q1qg01QLS4~!t0+1qO2O8Q1sQ4~!t401sO2!~5$m!~5H!#@a+!z~-!z@/!s+&!#Cb04nO2S50O2S51!#@l$52Q2VQ!zV$53O4S54O4S55!tRGS56Q4yg01R8Q26Q1:O2S57Q57!tG$_Q2^!$&Z$58!s7$^Q1EO1!wi&59Q59Q2oi2G2ro!v{$GS5!#OU$DS5;i2H2rv!s5$HS5<i2I2fc!s5$IS5=i2J2p!s5%JS5>i2K1F!s4$KS5?i2L1R!s4$LS5@Q4qQ57Q5?Q1cg01Rd!tb&AO1S5B!sD'>Q1cQ57O1Q4qQ1:Q5=!#9]$O1S5C!zP$_Q5<!{r$_!sK%58Q5;!s\$8O1S5D!s:$9Q5:!s:$9O1S5E!s:&2oQ5E!|V'O4S5FO4S5GO4S5HO4S5IO4S5JO4S5KO4S5LQ4|Q5@Q5LQ4}Q5AQ5?Q5K!s2$!tx$5JQ4}!ts&5I!zM$!tk$5H!sJ$!tf$5G!s2$!t^$5F!s2&2o!~'-SQS5M!t`&!s$03!zC%Q55Q4o!su$AQ5Ai2M1r!vs$MS5NQ!uf&A!s%$BQ5BO4S5O!zP+O2!sb$A!se$N!xa'PQ!w7&8Q!si%5OO4S5Q!s]%O1S5RQ4y!s]$P!sZ'S!t6'!sc$5QO4S5T!v?$SQ5T!v?'PQ5Q!us'NQ5O!s>'!tk%MQ5A!u]%S5U!uX$5RO4S5VQ4gQ4~Q5A!u%$O8Q1{!s6$8Q1{O2S5WQ4lQ54!u~'!u&&!|z+!u\,!tk&Q5RQ5VQ4i!s|'i!s|$2S!s|&2SO2Q4kQ53!u^'8Q5Ni2N1!{P%NS5Xi2O1l!s4$OS5Y!ut'X!ut,Z!ut$YQ5Z!u\'X!tI$!~'$[!uS$Q4IQ5!tk+X!tk,!tD&X!v|'\Q!su&!s/$!sd&O4Q2T!u8&2TO2Q4HQ51Q4y!z2$8i2P1a!to$PS5]!|>'8Q5CQ5DO4S5^!sx$]Q5^!zf'8!vW$M!|9$!yx%?!x_$Q31Q50!t$$0Q1!~[%1S5_!s{$0Q!#Ek%0O1Q5CO4S5`!t$$_Q5`!t$$!sH$5CQ5M!st$!t$$1WQ19O1Q1=Q4ng01T@!#GN&!#h'$Tk!sw%4n!#ni%O7O7Q2UQ2U!ui'UO2O>Q2VQ2V!w~'VO2Q4j!s%$!xG%jO2O=O;O;!$@<$1F!s?$7p,1FO2!#G46Q4~Q!#G`0!$@r&fcQ4~Q2_!s1$O2Q1{Q1{Q5Wp,1mp,1m!t$$9p,1mO2!#E_+!s-&!sB$!#78'2OIO;i2Q5lemm!#mr$Qg01UZQ3MQ3NQ3OQ3PQ3QQ3RQ3UQ3V!#`r+!#lF%Q!#l?%Q3`Q!#km%!#gJ;!#d`?!#e=$tQ3mO3g01WES5aQ3r!#dp%S5b!#hQZi!tGBmQ3sQ!#h4'S5c!#gb-!s`B5a!s`,O8O8Q3wQ3x!#ec$!#eW$!#eN$!#eF$!#e>$!#e6$!#d[,c!s+$X!#_v$!#^k$5d!#dm%<f1f2O2S5e!#MP%0f2f3O3!#c~'!#d+7f0!#e0%IO2S5fQ1?fIf7fBO5!#ch$!#c]$!#cR$!#cG$!#c?$!t0&DQ1?O3Q3KQ10f!#a+$@f0O!#g@$1f=Q1?f0O6i2R1H!s_$R!|8$Wl!#~;2!#MY:!#?%%!#S:/!#>xBgg01YNS5h!~D$:g01YhS5i!s4%Q!s/~!s/7!#?s$!#f=%!$7KI?Q1:fOO2S5j!$%-Q!s`$MO2S5k!#Jw$5l!#L:1R!$>++!#L76S!#`%$S5mQ!$AQONO2S5n!$%?<5m!$%?3!xI%!sH&!#Xx&PO2S5o!$$u2!#F/E!$Nl9>f=f<p!$Nf+50f;f:f9!$NI&p!$NGUf4f3f2f1!$N;%!tk4f0!$&N-Q1;g01ZBS5pQ3]g01[bS5qO1p,1mf0!sF']@S5rQ1q!s<1^`S5sQ1qf0O2g01`@S5t!s5$Q1A!#NS&!ww'uO2i2S2m'!}2$SO2i2T2t6!s4$TO2i2U2t5!s4$UO2i2V2t!#qL$VO2i2W2t!#Y}$WO2i2X2a7!s4$XO2i2Y2a!sl%YO2i2Z2a!sl%ZO2i2[2a!sl%[O2i2\2a!sl%\O2i2]3a2!t[%]O2i2^3a1!s5%^O2i2_2t!#Q9$_O2i2`2t!#3:$`O2i2a2t0!s4$afCQ!}}'!}o~!}ok!{g+!}ePLO2S5!$3w$S5w!}e2Q!}eAR!xl'x!}eB5l!}M9x!}MC5j!}CmQ!}C~!}CJ5u!#XH%S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^O!{=+!{7%p,2t1!{+~!{+8!z{Wk!z{WKO2S5y!z{&z!z{+5o!zt?Q!zt'{!ztCw!zt9{!ztDn!ztmP!x0$!zw~!zw~!zwWp,2t2!zo~!zo/!zfWv!zfWJO2S5|!zf&}!zf,j!zf?P!zf'~!zfCz!zf9~!zfDk!zfmOp!$hg6!zi~!zi~!ziBQ1v!z_~!zVZy!zVWIO2S60!zV%61!zV,n!zV?O!zV&62!zVC}!zV862!zVDv!zVmN!zV:Q1v!zW~!zW~!zW6Q4O!zOx!zFW|!zFWHO2S63!zF&!$3#+5k!zF?N!zD%5O2S66!zIB61!zI96!zIDy!zImM!zI=Q65!zJ~!zJ~!zJ+!zBr!z9V!#4w%!z9RGO2S67!z9&8!z9,v!z9?M!z9%9O2S6:!z9C!#W986:!z9D|!z9mL!z9?9Q6!z:~!z:~fA!z1f!z$W3!z$WFO2S6;!z$&<!z$,y!z$?L!z$%=O2S6>!z$C8!z$9>!z$C60!z$mK!z$?=Q6=fI!z$~!z$sf@!yx]!yoW7!yoWEO2S6?!yo&@!yo,|!yo?K!yo%AO2S6B!yoC<!yo9B!yoD3!yomJ!yo?AQ6AfHfG!yo~!yoif?!ygT!y^W;!y^Q4d!yT&C!yT+60!yT?J!yT%DO2S6E!yTC@!yT9E!yTD7!yTmI!yT?DQ6DfGfFfE!yT~!yT_f>!yLK!yCW?!yCRM!yC&F!yC,3!yC?I!yC%GO2S6H!yCCC!yC9H!yCD;!yCmH!yC?GQ6!yA%DfC!yC~!yCUp,2t3!y>B!y5V!~z&!y5M!#@q&I!y5,7!y5?H!y5%JO2S6K!y5CF!y59K!y5D?!y5mG!y5?JQ6J!y3%fBp!%GNZ!y8rp,2t4!y09!y#WM!y#R!$K~$S6L!y#,!$`~?!$|5$6MO2S6N!y#CI!y#9N!y#C4d!y#mF!y#?MQ6M!x}%fAp!%MO_!y&hp,2t5!xz0!xqW!#?FH4h!x`,?!x`?F!x`%OO2S6P!x`CL!x`9P!x`DM!x`mE!x`?OQ6O!x^%f@p!%S1d!xc^p,2t6Q5h!xR356!uR>D!uR>4eQ4e!uP%f?p!%U]p!uUMp,1mg01aaS6Q!uH'g!uH>C!uH?OQ4O!uF%f>!uH~!uH$!yv1S6RO3Q1;Q5pQ3]Q!$0e&p,1mO3S6S!sA$!$0e&!s<'T!s<$s!s<&O2S6UQ5t!s5&!$0g,S6VO2S6WO2S6XO!$|d$oQ6RO2Q6QQ6SQ6Xp,2MU!s4$TQ6Wp,2WM!s4$UQ6Vp,2MIp,3BUF!|A'!s$AQ!%^0~!%^0<Q5gOHeO4O2OBi2b3sfEpB212bO!$>%$b!s+$4!$=T$!s2-!s8+0124!yZ$cQ3AQ2dO3Q!%7d9Q3I!sF$!sZ$!%784J!sc&!%6x4L!s]/0Q3GQ!${z-|!s^%!${o2}!s=$g01b<S6YQ3~!$Uw'6ZQ6YQ41O!${]&42!sR$S6[!$Y#%6[!sH$4!sY'g01bU!${M>!tj$3i2c1x!s1$!$C0$0Q6ZpB1123!s+$cQ46!s~$7O1g01c6g01ddS6\!#7k%BO2S6]O1S6^fBfA!#8/%6]O2f?!$:h$g01eD!$Vl$eoS6_Q6^Q6^!$~D&g01fNS6`Q1=!s\$S6aQ6a!uz$fkQ6_!vp&6_O1Q1DQ!$Lo&6_Q6_g01gP!s9%Q1Df!v:$Df0O1!t'%6_!%#1$g01gm!v#%!wW&!s+%c!tX$ag01hP!un$_!uw'\Q10f0!v3'D!s:$`!xh%!#4;$cg01i5Q6]Q6]!%>^%6]O2O<S6b!s|%Q6bO<!$K-$g01ibQ1=Q4<O2g01jD!x`$N!s9'!u8&!uz%4<O2S6cQ4<O3O!%+Y&4<!%?e-6cQ1=O3O2O2!s['NO2!z?$!$L?2Q!$L96_Q10f1O2!$L@+!$I~E!%3A&!$Iz@!wt&10f0f0O!yX%9f0f!zS$!$Hj'!$Hd%i2d!%,>%!sC%di2e3z!%,m%ei2f3H!s3&!%1w$CO4!$Nw:g01j^!%@/&Q6Y!y''Q!vH%1!s6'OQ1Cg01k?Q1Qg01k\!sZ'O2Q1R!y6%!|J&l9!sB%Q1gg01l`g01mFO!%@;'QO2eO3Q1Tg01mlg01nH!%AW'6deQ6dQ!$PXYg0200!wW85bO6!%9awr!%8l/S6eQ!$P60!sz96e!$Q2Dn!$PP,!$PRK!vX&5dg020T!$g6&!%5f&1O2Q!$P?$;Q3yQ1N!%5Z$O!%5J;f0Q1?fJf8fCO!#8P$?Q1;Q5fQ1NfIQ!%zM$ei2g2H!zG%gi2h2H!%4k$!%5L$!#9;$!$Pb5f:O;!s0$!#9cAn0112001!%QN$!$P}$!sJ+0OB!#:W&i2i2A!s2%ii2j2HN!sf$ji2k2Hi!s2$ki2l3x1!$Fl$li2m3x1!$Fk$mi2n3x1!$Fj$ni2o3x1!$Fi$oi2p3x1!#5N$pi2q2x!sL%qi2r1!s~%ro").
Qed.

  (* [comment removed for export] *)
  Lemma memchr_words : forall (k : nat) (i : Z) (x5 x17 : word),
    Z.to_nat (n - i) = k -> (0 <= i)%Z -> (i + 8 <= n)%Z -> ((A + i) mod 8 = 0)%Z -> NOB i ->
    evt psegs POST (ST 0x27e00 x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) (Z_to_bv 64 CMAGIC) (Z_to_bv 64 HIGHS)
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
    - (* [comment removed for export] *)
      clear K. destruct (readable i ltac:(lia) HN) as [b Hn].
      pose proof (u8ro_read psegs m A buf i b _ BUF Hn ltac:(lia) eq_refl) as RD1.
      zstep. zstep. zstep. if_cases Kb; zify_cond Kb.
      + zstep. zstep. zstep. if_cases Kz; zify_cond Kz; [|exfalso; lia].
        replace (n - i + -1)%Z with (n - (i + 1))%Z by lia. replace (A + i + 1)%Z with (A + (i + 1))%Z by lia.
        apply (memchr_tail (Z.to_nat (n - (i + 1))) (i + 1)); try lia. eapply NOB_S; eauto; lia.
      + zstep. zstep. rewrite <- (res_found i b ltac:(lia) HN Hn Kb). finish.
    - apply (haszero64_clang _ (bytes_ok_xor _ c (bytes_ok_map chunk) ltac:(lia)) ltac:(rewrite !length_map; exact CL)) in K.
      rewrite In0_xor in K.
      (* [comment removed for export] *)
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

  (* [comment removed for export] *)
  Lemma memchr_mid : forall (i : Z) (x5 x13 x14 x15 x16 x17 : word),
    (0 <= i <= n)%Z -> NOB i -> ((bv_unsigned x14 = 0)%Z <-> i = n) -> (i = n \/ (A + i) mod 8 = 0)%Z ->
    evt psegs POST (ST 0x27dd0 x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 x15 x16 x17).
  Proof.
    intros i x5 x13 x14 x15 x16 x17 Hi HN H14 Hal; pose proof A_bound as AB.
    zstep. if_cases K; zify_cond K.
    - (* [comment removed for export] *) apply H14 in K. subst i. zstep. zstep. rewrite <- res_none at 1; [finish| exact HN].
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

  (* [comment removed for export] *)
  Lemma memchr_head : forall (k : nat) (i : Z) (x5 x13 x14 x17 : word),
    Z.to_nat (n - i) = k -> (0 <= i < n)%Z -> NOB i -> ((A + i) mod 8 <> 0)%Z ->
    evt psegs POST (ST 0x27da8 x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 (Z_to_bv 64 (A + i + 1)) (Z_to_bv 64 1) x17).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_memchr ()) [] "#-Okp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g01eoS10g0211Q10g0000S11g000NS12g0011S13g001OS14Q!s%1g0024S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<Q!s%'g00@gS1=!t>$1ddS1>g00=gS1?g003nS1@Q1;p,2a2O2S1Af4O2O1S1Bf5O3g002YS1Cg0034S1Dg003PS1Ef5O2g00:@S1Ff5Q1AO!sc$Gg004XS1Hf6O1g01b<S1IQ1=Q!uZ$:\S1Jg007hS1KQ!tE+0O2S1Lf7!sx$9bS1MQ!uN%NO2Q1EO3O1S1Og00dKS1Pg00I;S1Qg00J[p,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fc!th$p,2a1!v9$p,3bufp,1mOGS1Rg00PVS1Sg00LBS1T!tW7f7p,2t1p,2t2!tc,g00=AS1UQ1;Q1KQ1Lf8O2S1VO2Q!s;&J!v9,1O2S1WQ1M!xr':!xj%XO1S1YO2S1ZO2S1[!sa'?Q1Af8O2O2f6f5Q!t4,V!sj$5O1O2!t7,!s8'S1\f4!vKY2t3p,2t4p,2t5p,2t6OOp,1F!t1-!z{,>lS1]!s4$!s++!s//!s%+!{@$^O1!s$%S1_!s/'`!s,%a!s,%b!sH,cO2S1d!w~$g00M`S1eQ1<O1S1!wy$g00NBS1gQ1QO1O7O3pB1000!s+5i203x17pB1120i213x14!s3$1i223x13!s3$2i232x5!s2$3i241i!s1$4S1hi251kpB0125Q11Q!}=-!{l$0Q1Bg011:S1iO3Q1GQ!|9%Q!{F$6>S1jQ1CQ1DQ1EQ1LO2S1k!s7'KQ1Lg008ES1lg008eQ12Q13!|:&mO1S1n!zd%O2S1oO1S1p!|a%E!wN'!#3@%q!s6$:O1S1rO2S1sO2S1t!t6$!tJ+AO2S1uQ1FQ1AQ1s!yM%!sD+!z4$v!sD$ZQ1Y!~[%w!s,%xO2S1yg021RS1z!um'>!z[&9O2S1{O1S1|Q!uz%!~{%1fNS1}!t'${!~U&S1~g01fkS20!si$1!sr%O1Q1l!s]%O1!s?$0g01gP!s9%Q1lf!s>$lf0O1!t-&0f1f0O3g01gm!s1$2O3i261y!wp$6i271x!s1$7S21Q1|!sn$}Q1Ef0O2!s?'2Q1{O1g01hPS23!sI$!tc%1!uT$1f0!sP%Q1lQ22g01i5S24Q1{Q1{g00AAS!y&&{O2O<Q1iQ1EQ!s9&EO2S26O<f4O4Q1~g00jSS27Q!x5$28!w='pO2S29g01ibS2:!s9$!vs$;O2S2;O2g01jDS2<!wp$F!t-$;O2!v7'}!s7'S2=Q2;O3!xA+2;!tQ$!sO&2=!#6t$!xa$}!t4,<!s8%1g00k8S2>Q1W!xj$S2?!to'WO2!s1'YO2Q1v!|k/S2@g00kiQ1qQ!z7$2A!tt&1q!s^,rO2!s<'sO2S2B!si1!zA+qO2S2Dg00lQS2Eg00lm!t#%f1O3pB0!~+$82Ha!w\$8S2FQ2DQ2E!sf'sO2!t$+!sF$Gp-0!s%%!xD'1g00mQS2Hg00n1S2Ig00n]S2Jg00oIS2K!zx%02S2L!sW$iO2S2MQ!s?&229S2N!s1&b!s-%3CS2O!#6u&2PQ!s_$g010[S2QQ2QQ1i!}Z$2RO2S2SO3S2T!sK%!sC+2S2UO3!{4$1YS2V!xe$2ES2WQ2IO1!s?$2eS2X!s5$g013ES2Y!sh$Y!t;%4AS2Z!|M$f2g013cS2[Q11f3O2S2\O4f1Q!sF&O4g014_S2]!s5$g015=S2^g015aS2_!s;'6LS2`g016kS2aQ2ag017KS2bg023aS2cQ!sQ&Q2`Q!sG$Q2bg017kS2d!sB:93S2e!sB;WS2f!uA%;oS2g!|Q,hg01:eS2ig01=YS2j!sL%:BS2k!sL$4!wB+lQ!s9&5O2S2mO3S2n!ue$<RS2oO7Q!tM9Q!tH$Q!su,]!#6U&2!}T$qg01WES2rQ2nO4Q2oO7O7Q!u]9!t1Bng01=2S2sQ2h!sq&g018OS2t!s]7f5O6S2u!t>$1eQ2aO1Q2^!tFVqQ2r!tA,!srD!uQ:!tr96O6S2v!tOBmQ2iQ2l!tO&S2w!tT/!s~97O6S2xO8O8O8g01><!sL,bO2S2yg01>^f0f2Q25g00UTS2zg00ehS2{!#5P$2zg01?Pf0f2O2Q2{O3dg01@<!yt%f1O3O4S2|i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#9J$=i2>4__x3!s4$>i2?4__p!sP%?i2@4__p!sP%@i2A4__p!sP%A!#4W4Q!#8B-1?!#;&$S2}!#7z&f2Q2}!#8?-}!|?$f!#83%!sI$3Q1EO3Q1Cf6Q1Ff!sC&f8!#Ab712<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q1PQ1QQ1RQ1SQ!#GH9@!#GH6!#F5,LfAO2S2~O2S30Q!#Ff1AO2S31O2S32f?f>!s],2~!#Fl-S33Q1\f=!#F_lS34!#Fb$!#EH$Q!#E;$Q!#E6,!#9[$fA!v{+4!v{$f4!u-$f5f7f;O9i2B7__arith!yC$Bi2C7__sat19!s7$Ci2D!s7%20!s7$Di2E!s7&1!s7$Ei2F3z18!s3$Fi2G3H!s3&Gi2H4cstr!s4$Hi2I3Hk!sl%Ii2J2AB!s2$Ji2K3Hal!yp$Ki2L2HN!s2$Li2M2Hi!s2$Mi2N2H!#FV$!sD%!#@z$!zj%!zb%!zZ%4Q10Q1h!zT$!#Fz5Q2Qf6!#Bu$!#Fy,Q1jQ1yg024Ef9f3f2O3g01YhS35Q1n!s%$=g00T0S36Q1nO1S37g0260S38Q!#Fs&Q1>f:!#;E$0SNS39Q1n!{l$3:O3i2O1b!to$OO2Q!s}-Q37Q!sk2;!tn$3:O!uH%O!{-G:!{-D;O2S3;O2!{',2;O2f9f8!sM,3;!#Nd0\f7p!#NTq!zp<f0!v/<=!v/+g026N!sB0>O1f1f0O5g0283S3<!s;&Q1oO2g028KQ1Q!t:%L!s\%f?f2g029m!v7&?O2O1S3=p,3BUFf1Q1zQ!sm%?!sm&Q1F!#H\%?O2!#G'$3>Q!#J3'3<Q1lQ1Fg02;HS3?!sa'22!s,%!#HyCQ24f?f?!#HZ$!t^$<Q1oQ1p!#Hl&!t@$@O<f0O4Q3>Q!#LD4@O2S3AO1S3!{I$B!#K@'!#HE&3!~i$KQ1lfBO1!xU-3S3CQ!#LO>21Q3BQ22Q3A!uDKQ3AQ3A!u4&3A!uG$!td%!sZ$Kf0!tO,!sa%S3D!ti&!t2&!t_+!#EN$lQ1lQ3Dg02;jS3EfB!u?'!v@&!sa%2O<O<f;O4Q3CQ27fCO1!#H<&lfCO1O2Q28Q29Q!#L&-CO2S3FO2!#:a/!s7$!v^0FO2S3GQ3F!#:d,3F!#K}-3G!#K}8D!#K}%!tD%fE!t91fE!t81fEO2S3HfE!t6,fE!t50H!t52f!ti$I!t0$?Q2@Q2AQ2CQ2FQ2G!#=:%!#Hi%Q!#Hb%Q!#H=$1O2S3JQ!#H&%!#B>R!#Ax?hQ2sQ2m!#Ax&3K!#An:3O6!#B;,3KO8Q2yQ2|!#@l$!#@`$!#@W$!y?$<!s+$?S3L!#?d&!#NN%!#6h$Mf1O!#O/%!uT%N!#>o3?S3Of0Q1FfKQ1AO2fKfEO3!#;E$!#;%$!#:v&P!#;/%2!s7$Pi2Q3z!#;^%Qi2R3H!s3&R!#;B$!#;;&S5cstr!#;/$S!#;B$!#;;&T2H!s>%T!zv$<Q3=O2O;Q1=Q36Q2X!#9R%PO1S3Qg02<NS3R!#4n&3=!#N@'4Q39Q3PQ2HQ1nf2Q2W!s`&S!y-$3g00;<S3T!#eS$;ZS3U!#8Z/@O2S3VO2S3Wg00>DS3XQ13Q14Q2pO1S3YO1S3Zg00?QS3[Q3ZQ1Eg00@4S3\!s4%!#3?$]O2S3^O2!#<P%36!#^2$3_Q36Q3PQ3_Q!u6+f0!u511<g02=SS3`Q1mQ1;g02>>S3a!s1&gS3bQ1mg02?ES3cf0O1O4O3S3dO2S3eQ1fi2U2bsn10112700021112U00!t'%!uf'@Q1mf4!#Be$fO2S3g!#<E&S3hQ!vA$!#;F,VQ3^!|g$!sB&1Q3V!y|$=Q!uK8!sa%!z:%i!uV/eQ1f!ti7gO3i2V1z!tQ$VQ3TQ3Q!x;03Q3SO3S3jO2Q3Q!tG2f0!t$BW1o!t$$W!uP%g02@ES3kf3O1!wj'_!v>%!u&%lQ!v-,Q25!sD+!v\03O2!v^%m!#42$!sK+!t#%O2Q3mO3eQ!x8'Q!x3$Q!x-$Q3cQ3j!x&%g02Aa!sX$6!v`-3W!vV,f0O6!wN&1EO2g00A[S3nQ3V!s[$!{%,@!t/$WO2!wv&g00B<S3o!x0+6g00b<S3p!sO%g00E>S3q!z{$;Q3]O3S3rO3S3sg01F6Q3WQ3Z!s>$O6!uZ%g02C!#>z'3s!ts'!wO$d!vP$US3tO5S3u!uv&!v9&uQ3mQ3_e!}=$GRS3v!#CD%!#I'?Q3[!}9$9O1S3wQ1M!#hl,!s%2]!sA4!#iJ-!#Ub$3xO1S3y!s2%z!s,%{!#h}'3|!s1'!s9,}Q3\Q3wQ3}!~:%~g02E5g02Eag00V4S40!tr&!t&$41!#fR&]!#W%,42O1S43O1S44Q3\Q!sL%!t=$2O3S45Q3[!s;'yO1S46!sL&46O2O3Q3]O5S47!t%$6O1S48Q1Sg00R4S4!z1$!s+@g00Ra!#41$4:!zb%!#ER$2Q4:O4S4;!zw'3!s9&!sK,2O2S4!st+!sd,s7!sd+=!sV-gpO2S4>!tR1!s\-!t/1Q1[O2!sL43s11!sM&O4S4?!t,-raO2S4@!u_7!se&f=!u93s1O2S4A!t[69!u9+B!sV'f@O2S4C!u6<5!sY+D!sW&?O2S4E!sQ5t4!sQ+FO4O4O4Q1f!wn=!s_&Q1\!u640!vB62s8!vA-G!tD,!wF$H!u6<!tc,I!t?&32!t,7t!wo'S4J!u2$!sh+!t/$K!u9>p,2s2!sd+L!t5'0!xX90!sP+M!z5/!wz$N!t-<!zy,O!vV'n!#7B/0O2!#Gi%OS4Pf4O1S4Q!u_8!x@,R!wm%O4!#u~7]Q!#u-+O2S4S!#No8S4TQ25Q36Q12Q3wO1S4UO1S4VQ39Q4UQ3~O2S4W!#9$$4Vg00TRS4XQ1QQ1dO2Q4WO3dQ25Q2zQ40O2S4YQ!#^B%0VTS4ZQ3~O1Q40!sM&36g00WTS4[g00X4S4\Q1!tn$]O1S4^!tD$]g00X`S4_Q!sD$Q47Q48O4O2S4`!tW&^g00Y@S4a!t,&`O3dg02FM!tg$!uS%!#8@$!#90$0Q3rO3!#8K+tQ4Q!#3p$[WS4bQ4[g02H:S4c!xk$7!#m<%4!uY$_Q4cQ4dg02Hcg02ILQ41!w]$5f0!|0=!s+%!#4Y&!#;:+KQ1LfBO2S4e!#TT-!|U'4<Q4=O4Q4>Q4?O4S4fQ!#3G@>!s`+AQ4BO4S4g!s@&AO2S4h!sV'DQ4CQ!~:'S4i!~=4GQ!}?,I!u,1?Q1AfBO2O2S4jO2S4kQ!|v%S4lQ!|l3L!sb04e!uR%MO4S4mQ!|3,OQ4EQ!{',O5!{,$!wv%1d!sd'8O2S4nO3!z|'!sM$mO4!#Q#&Q4bg00\_S4oQ4TO2S4pf0g02J<Q4pO1O;!#DJ%3UQ3!#?L$!ti$=Q4[!s/$<O2S4qQ4_!s4%f0!}M05!ui%rO4!sH+Q4jQ4rO4S4s!#EX'4t!#EX31!#EX&!sB&1Q3!#S;$=Q!t=-Q3i!ss$Q!ss+VQ25!sH12Q3fO4S4u!{a&qQ4uQ4uO3e!t7&1EO2Q3nQ31!#B<72!#B<'Q3o!tg+6g00CjS4vg00DRS4w!t7$rO3S4xg00EiS4y!s9$!#B+-!tf/4x!tf$!t[$qeO3Q!#AV'!xN&!yw/!y;/!xr1!yA%4Pf!{m$Q!#5'1!#4d8Q3[Q!#B:5]!#A}3!#BU03Y!#A\'4z!s1,{O!#Az24|!#Az%4|!#@}$}g00OjS4~Q4w!#A0+1]!#M}$50O1S51!#A^+!sy$2O3!#A[,YO1S52!sI&52!s}$53Q3]O4S54Q48Q1S!|T1!~U/gQ!}}0kQ!#=95!w%Dr!v}0S55!$0,8!vZ'aO1S56O1S57!v7+58O2S59!#9@8!zw$!#9,&4}O2S5:!#9,&Q!#9$$4SO2Q5:O3dQ!#8u&Q4ZQ4}!#8p-!#8S&Q!#8N'!v?$O4O2S5!$#l%4^Q4a!s^%5;O3dg00Z1S5<!z`$qQ4bQ4o!vp4!s+5!#7C9CO2S5=!#7CF5>!#7C;4E!#7<05?!#7<%BO2S5!s[+!#Bu%g02KaQ!#41%O3O2Q!#Bd;!#7M<3FO2O2S5A!#7C&5B!#7CA5=!#7C+5C!yL5g02L>!te1!}W1!x{;O2i2X1tpB012X!#3;,vQ4wQ4j!#<|$!#5P%f0O5!#3D+!zV&!t#9!~X:4!~g4!#N24!s;/!s/'50!{?'D!~]-5E!~p3!s$3S5F!#3$%5F!~%%Gg00]fS5Hg00^RS5I!~Z&!#MU-!s~$!~u01]!#NC$5JO!#3E,!t[$!sN&13!ts$S5K!#Ca0]Q42O1S5LO1S5M!td'NQ3\Q5KQ5N!td%OO4S5P!#3d%!vw&2z!#A-$_DS5QQ1;Q4rQ1[O3S5R!#Dr6!#QI-!s;+_!v5;SO2S5T!sn6!#3K-UO2S5Vn010!s#$20000S5W!#3\E5GO2S5X!#3\159O2Q5X!#3\25G!#3\AP!#3\'Y!#3\-!s^$5Y!#3\$`1S5Z!zx$!#3Y6!~]/5?Q!~4/5A!}x6!}F/!|}7!#?b/6!~'%[!}'4f0!}&;!|}$6!xQ%Q5R!#B'%59Q3qQ5K!s2$OO3O3!s?,4nO3!wP-101Q5Wg00baS5\Q5RQ58Q5SQ5UQ48!yp$O!#kp%5SO2!s1'UO2O9O4Q5RQ2z!#J&$f0O2S5]!wT&!z#%5[!z#$f0O3!tq$!sA-!un/8O2S5^O2S5_!sV,!#v9-!#4~/!s+5!#7{9FO2S5`!#7{E!#7x;5@!#7x/!#7u%E!#Nd+DQ!#G[4F!t8%S5a!#7xJ5a!#7e%!#7bB`!#7b'!y`B9O2S5b!sT%!#7e0!y@$f1Q5TQ!}H3!#x-:i2Y2KbpB112Yf1!x4<7!t=$!#3_$cQ2{O3g00feS5dQ11!#Eq%5_O2S5e!#G=%2zg00fHS5ff0!sG&1[O2S5gO2S5h!sj$!#GI$f0Q5^g00gAS5i!s1$2L[!yQ$Q1=g01l`S5jg01mFS5kg02N=S5lO3S5mf0Q5mQ5dQ5jQ5k!s+$jp-0f0g020TS5nQ2EQ5ni2Z1cn0112Z0003!v4%i2[1e!tO$[g01mlS5oQ5lf0O6Q5ng02NcQ5n!$C-$212Ti2\3Heq!s3$\!#Kr$g02OB!#e2$O2dO3O2S5p!#H$$2zQ5fQ5^Q!ud%q!ud$Q!vK%5g!v@+Q5f!v~&:O2!|r%r!v711ZQ5iQ1Zg02O^!$AO$!#{O+F!#{O,3I!#z-$5s!#{H4Q!#{C$F!#{C$F!#{CKFfF!~r%!{]$!#{C&3@O<f7O4Q5s!#{85GO2S5tO1S5uQ2QfI!#{835tO!#{8&I!#{815v!#{8B5uQ22Q5t!#{8K5tQ5t!#5/&t!#{8&IO1Q!#zx$IO!#zx@Q3EfI!tz'!#zs'I!#zs'BO4Q5vQ27fJ!#zs-J!#zs9JO2S5w!#zs1!s7$!vA0wO2S5xQ5w!#zs,5w!#yd-5x!#zs8KO2S5yO!#zv,L!#zv1L!t;1fLO2S5zfL!#zv,L!t80z!#zv2MO2S5{Q!#zv6!#zp4!$Cv$!#zk+!#zTYiQ!$Bm%YO2S5|!$?&&!s^@5|Q2sg01;!$Fe$!sf%qO2S5}Q1;O3S5~!$B$,!#z|8!$;D,YO2S60!xR$Y!$Qp%f!#y,$!#z?/!s+$P!s+$Q!s+$!#y~/!s+$!#yu/!#3e$O3O2S61!#3D/b!$Rn$6!$>s$!zZ&1C!sH+!$<|%63!sF&!$=#$f1O3S64!#^0%65!s>&1f0O3S6!t-,!sP$2S67!sd$S6!$<~%Q68!sX&3f2O3S69!s>%g01@[!t@%f1n20!#9S&120!#6N&]1m!}5$]i2^1n!s1$^S6:!u/&6!$W~$]!s+$^S6;!#8e%mf;O2S6<Q1Z!u1%=!z7&!s9$O3S6>g01c6!#3i+IO2S6?O1S6@fIfH!#:F%6?O2!#:Q/!$Pe%!#>u0IO2!#>r-Q1\fEg01eDS6A!#4y%6@Q6@!#4c16?O2S6BQ6BO3!#4RB6@Q6B!#4MI6?Q6!$3#%!t2$O<S6C!sh&6CO<!#8:+I!$4c3!uA$pO2S6D!#8A;!}9$2!s,%!#8AGIfI!#8A%I!#8A2:O4S6EQ6D!#8D/5wO1S6FQ2QfL!#8:,5x!#82%L!#8216G!v^DFQ22!s~$!#82JwQ5w!#82&w!#82&L!#82'L!#82EL!tz'!#82'L!#82'EO4S6HQ6GQ27fM!#85-MO!|Q$I!#885MO2S6JO2S6K!#8;/6J!#8;1!sK%LQ6J!#8;,6J!#7%-6L!#7%'S6M!#8>/NO2S6!s'$OQ!#8A'OO2S6P!#8D/O!#8D1!sI$QfO!#8D,O!tA0Q!tA-R!s[&PO2S6SQ!#8G7!$4<5!$42-!$NVBr!$3\+!$3/@!yN'1f0f0O!$df$<f0f6O1!#72k4Q!{N%!xc0!xT+6KQ6MQ!w6%6PQ6RQ!v2>!$7K6!$Y&$[Q11f!v}$T!$Xf-S6U!$7`Y3KQ2wO7S6V!$6v'6V!$6vG!y-%1Q1CQ3MQ1Ff0f!$LP$6W!s:$NQ1Ff!t{&XO2S6Y!$Nn4f0Q1AfUfO!$6s6!wNYfBO;!s0$Y!s6%!s2-Y!u-$!#Ut&5cQ40!#H-+!#KH+Q5h!s@$!#K-,Q!#Hq-q!s^0!#Hf-r!s^11ZQ!#=3,62!s^%1!#=$063!s=&IQ64O1!#<p&Z!s7$6O!t&'67!sM$S6[!#<`&[!sH$9!sY'g01bU!#<Y>!te$6!#5]$S6\!tV&6Z!wP$6!s+$7S6]Q6=!t#$>O1g02QEfIf<!{@j3LQ!$<]&U!$<]$!xhrf;!$3;$HQ1KfI!#98,1!#r_+!#=q+LfJO2S6^O2S6_Q3XQ3ZQ!$;#%!s_%Q!$;#%!#:#-`O2S6aO!#sG&!#s3-!#>l&KO2S6b!#>o-S6c!#s,'6d!#s,26^Q6aO2O2Q6dQ!$>I$!sB/!sn0e!#6j%<Q6eQ6eO3e!tL-@Q1;Q6_O2!sv'3o!t'+6!#eM%6_Q!$5P'6`O3S6fO3S6gQ4y!sB$Z!s<$!zs%1<Q6gQ6eQ1<!#r:6!s+;!#Yr&6cO2S6h!#YVP!#YF$G!#zm1!s=&J!#Y]:5yO2S6iO2S6j!#z}+6k!#Y\A6j!#jC&6!#z`B6bO2S6m!#YbH>O2!#Y_'S6n!#jI-V!#tzV4!#eY23!#t^/S6oO!#e\26p!#hk%6p!zw%qQ!#th-!$6j'1MQ!sd$!#ha+!sA/3z!sA&6`O4S6r!#tR/!v}/!v^86h!vK+!u{0!vI&!#su-]Q56O1S6s!u9+2S6t!#g4E6qO2S6!#{]&!#g4'VO2Q6u!#g426q!#g4@!uW$O4O2S6vO!#g4,!s^$6vO3dQ5!$\3&!#seaL!#Jq-S6wO2S6xO2S6y!|>WH!|>9K!#bu@LO2S6zO2S6{O2S6|!|H-}!|HC|!|H+~!|H7l!|5G?!|5/70!y8-!xi;!#iT%X!#4{&mQ6fO3Q6c!#sE$!#82&6i!#7u3]!s%65MO1S71O1S72!|I-73O1S74!#8L%74!|N$75O2S76!#8G96zQ!$vG'O2S77!#8='78!#8=25yQ76!un$78!#8=25y!sn19!#8='79Q79!#8=6iO2!sv'3o!t'+!#8='i!#8=+75O3S7:O3S7;Q4y!sB$Z!s<$!#8='7;Q79!#8=8!y%/!xb86y!xb+70O4S7<!x=B!#5LE!$'H61!#we073!x%/=O!#5_27>!s95?!#5r%7?!xJ%@!#5r/!$'%'1MQ!sd$!#5r+!$'g-!t:$2O3Q75O4S7A!#5r0}!#}IG77O2!#lW,!vQ-!#5z2]Q!#5r/7B!#5rE7@O2S7C!#5r16tO2Q7C!#5r27@!#5r@!uW$O4O2S7D!#5r-!s^$7D!#5rnM!#5r/7EO2S7FO2S7G!$&_87H!#5uAI!#5u8LO2S7I!sS'!#5x06J!#4I$FO4S7!#5@$7K!xBCl!#qk<7G!#5hF@!#5h,O4S7L!x~+!x_;!#5h2{Q7:O3Q77!#5h+g02RmQ6x!#5j242O1S7M!#5>&M!{r%N!tO$!#5;2g02TTS7OQ1JQ7E!#=R0!s%~!s%gX!~^3!s$~!s$&S7PO2!vp%2S7Q!$YK'!$=Z$1JQ6wQ1sO2!#PI%!xs+7Of0!s]&Q!s]+V!#8s/!wI%6wQ!t10RO2!#8^&xO2S7Sg02U2Q6w!$=c$!t10Q7S!t2+RO3eQ4vg02V_S7T!y;$!#8}'NO3S7UO3S7Vg02WK!sD$Z!s>$!#9#+VQ7R!#9#8!|=E!{e/KQ6J!#;B+S7WO2S7X!#5t0LO4S7Y!{w@!$=lH!s2+!s%74!#9G'S7Z!xH5[!s95\!#9E&\!|Q%]Q4~Q7T!$1Y/17O1S7^O1S7_!#9:,[!#9U/1MQ5LO1S7`!sI-Z!#9]&NO4S7a!$=}5!#5VBQ7Q!#5W27IQ!#5+$Q1fQ!vr+!#9k24!vL1!%F/$7bO1S7cO1S7d!u|+2S7e!#:0F]O2S7f!#:017BO2Q7f!#:03]!#:0Aa!#:0'g!#:0/]O1Q7g!#:0nN!#:00h!}+%i!#:,9j!wU=l!#9~6MO2S7k!sL'!#9~1N!#9~,lO!$=bP1KQ6N!|d/mO2S7n!|d+S7o!#:I6i!$=b$7p!#:LAA!#:L/O4S7q!}S'e!#:LD7TQ7FQ7UO3Q7Q!#:L/Y4S7rg00aWS7sQ!~d$!#:-5Z[S7tg02[8S7uQ1EQ7mO2!u]%v!#HM+w!#HM/7tQ7u!$,-&!u@%EO2S7xO2S7y!s?&7XO2S7z!ss'{Q!sk&1Q1E!#7X3tQ7u!$-%'7n!v0$1O2Q!tR+V!sb&7W!sb8!$t\%!t9%|!s]/!#8D/!sQ&Q7W!sR'}O2Q7zQ5iQ7Wg00i0S7~!t3$!#rZ&M!#rZ,5{!#rS$80!#rS;M!#rS$M!#rSKMfM!#rS%M!#rS2>O4S81Q80!#rS/6NO1S82Q2QfP!#rS,6O!|s$lfP!#rS18!#v3C82Q22!s~$!#v8JN!{w$!#v8$N!#rS&P!#rS'PO!#rSDP!tz'!#rS'PO!#rS&IO4S84Q83Q27fQ!#rS-Q!w|$85!#rS5QO2S86O2S87!#rS/86O!#rS0!sK%8Q86!#rS,86!#q8-88!#q8+89!#rS/RO2S8:O2S8;Q!#rS'SO2S8<!#rS/S!tD1!sI%=fS!#rS,S!tA0!%Mw+S8>!s[&TO2S8?Q1!%#l8!%>122HQ2IQ2J!%K2$!%J@+2RO1S8@O2S8A!sB'SQ2MO3S8BO3Q2VO2!#p8&O3S8C!#p='!#ov[!%$$94O6S8D!s[<u!s@<!s=:!%DcG!$,@/xO7O7O7S8E!%FBZ!%'&E!%E|'8F!sVBlQ2i!%'Z,8GO7S8H!ti,!tR[g02[US8!%-?$j!v&'lO3S8J!$0\%!#Xp+3S8K!$1KG8K!vn2O8!#u:H!s+$?!s+$@!s+$Ai2_4__p4!s4$_!{361Cf2Q1Cf3!|;$Cf4Q1Ff0!$1r&5!#;z$S8L!}v&1Ef!s6$M!%E}$1O2S8NO2S8O!sG+Q1KQ1?!%FB$S8P!#=g,8Q!#8-$8Q!t-&!%FW?!%FQ/!s+$_f0Q1wQ1uQ1tQ1kfYQ1AfPfSO8!#qKj!ue$6Q7yQ5iQ1EQ7~Q1EQ!#8k$!#6$/!#5q'87Q89Q!#4S$8<Q8>Q!#3O9!$8E{!%QY,!$8rF!$7wJ!x9%EO2Q2B!$7lo!w%%!#NO%{Q7}O3eQ7rQ7xQ7XO2g02\8!s3'O6!#OV$]_S8RQ!#B=$3S8Sg02^K!s6&!st,8SQ7}!#r]>!#Fj>!#D^,!#V7%h!#Ql/8T!#K\3kQ!#Fb$S8UQ1fQ!#D~A!#OS<]!#OJ3!s>14zO1S8V!#O138W!s95X!#OD%8X!#3x$Yg02`4Q8R!$Z<5!sf$!#O6,E!sA-V!sA&53O4S8Z!#O-/!ue%!vq&!#Hb,!#HQ77vO!$e[/8[!#ah9!#N^+S8\O2S8]!#NaE8YO2S8^!#Na2eO2Q8^!#Na28Y!#Na@!u]$O4O2S8_!#Na-!s^$8_!#NanO!#Na/8`!yy%a!#p\U!zr08`!zr1b!#b%8N!#px@OO2S8c!#O0'!w}%d!#O0P8c!#8G-!$ug%!#O,$8f!#O,58a!#O,$8g!yZ1l!$Tn2!y,;!#Nk-!#32%nO3Q7v!$eB0!z=&!sl9Q!$eBM!#Vl,7^!}>3!s$3S8h!}N'h!}N%iQ5HQ!$db'!#Y\'7_!}G8E!s<'5K!#l_%!s/$!sq%jO4S8k!}X&!uV&!$^N%QQ1;Q8TQ7xO3S8l!}+4!}2+b!t|1mO2S8n!sU7]Q7cO1S8!#}Z'S8pO2S8q!$cc18r!}tGiO2S8s!}t28]O2Q8s!}t4i!}tBk!}t+t!}t0iO1Q8t!}t$!$c^6!{@/!zY/!zH3!|{/!#R?&!{?$1!#VU/!$c7P!wg+s!$c%'8]!$cB+8j!$cB,8]!$cB68rQ5\Q8lQ8\Q8mQ8p!$c=%8j!#OY%!x;%u!s4'p!$c@%8lQ2zQ!$c618b!yA$!$c6<!#3m$!#4u'Q!#4u-!#4%-!sm,!$cMdR!#6&0v!#51$w!#6&cv!#6&0x!#6&8Q!#6&:8:!#5x/!#5uQ:!#5u-y!#5u,!#5r6w!#qD@!zM,y!zM:Q!$c|&8nQ!}a3!$c|<`3KalpB112`!$c}7!x{2P!x{@S8z!$T2$26!#T_&EQ7yO3S8{dS8|Q8{!#\j&y!sD$!$T2%!#^>/!t@2S!t@4S8}!tC$S8~!xD$90f0O2S91!$ai-1!#]]$6!t23!xq$1EO2S92!$bl-90!t_/f0!sJ&3!$be08~Q5iQ8~g02``Q!tV$!#]u+S!#]u,8=!#]u$94!#]u;SO1Q22!s,%!#]uGSfS!#]u%S!#]u2DO4Q94!$be5TO2S95O1S96Q2QfV!$be395O!$be&V!#^+197!#^+B96Q22Q95!u9KQ95Q95!#4T%95!#^+&V!#^+'VO1O!#^+BV!tz'!#^+'V!#^+'OO4Q97Q27fW!#^%-WO!$be8WO2S98!$be1!s7$!vA08O2S99Q98!#]{,98!#\`-99Q!$be7XO2S9:O2S9!#]x,Y!$bh1Y!t>1fYO2S9<fY!#]u,Y!t;0<!t;2fZO!$co$!#QF4>!|W,^!#6a/9=!}t%!vB%9=!s1+!|p$9>!v['!}@-`O2S9?!sj/@!sT$!#U:0!#Rb~gQ11!~Y%9A!#RmG9A!#RmS7M!}x%7M!$ccCi2a!%_&%!$Ih$a!#S-S3O2S9B!#4T-8~!#4$%C!#4L$6:Q6;f0!#5l2UO!#7-7S9!%aR%3S9E!yE'D!yE$S9F!#4Y+V!$_+3VO!$_+%9G!#4`;!}'$2!s,%!#4`GVf!#mK$1fV!#4`2GO4Q9G!#4`/98O1S9HQ2QfY!#4V,99!#4N%Y!#4N2I!#4NCHQ22!s~$!#4NJ8Q98!#4N&8!#4N&Y!#4N'Y!#4NEY!tz'!#4N'Y!#4N'RO4Q9IQ27fZ!#4N-Z!#4N9ZO2S9J!#4N2!$^x29JO2S9KQ9!$^x-9!$^x/9K!#4N8[O2S9LO2S9MQ!#4N'\!#4N1\!#4N1\O2S9Nf\!#4N,\!t;0N!#4N2]O2S9!$`#$!#4Q?aO2S9P!#3h-Q!#4T/QO2Q!#4I7cO2S9R!s_/S!#4w%T!#4L11!$\z7!#kc-!#f4?!#g+$m!s/'l!$p]&!tG,UO3S9VO3S9WQ2r!sO&!s^+2lO3S9XQ9UO3!$`vG!#fs$S9Y!u0&!wO&Kf0Q1Kf!tH0!yD$[!v3%!$]Q$S9\!|@/!#eU-S9]f0fcQ1L!$}p%!#a,:!#5'S!tq+Q1LQ1Kf!&LI1!wy'VO2S9!$Ub,S9_!#Bk'!sb+W!sF/`O!$3e$!#K3T3iO2S9!#Yp8S9b!#JoLf0!#Fr-!#Jk1S9c!#Jn%WO2S9d!#Jq8!#>M$e!$%x&9f!#JwT9!#Jw-9g!#Jw,S9h!#Jz59!#Yn%9i!#J}D!su$!#J}+S9j!#Z6-n!#Jg:!#GH$!#9W+W!#9W3W!#9W'k!#9W;W!#9W$W!#9WKWfW!#9W%W!#9W2HO4Q9k!#9W0:O1S9lQ2QfZ!#9W-!#Q>$l!#7:$!#9W-m!#9WC!tW$9:!#9WL:!x+$!#9W$:!#9W&Z!#9W'Z!#9WEZ!tz'!#9W'Z!#9W'SO4Q9mQ27f[!#9W-[!#9W39!%%F1!s7%!v/&MQ9!%%>,Q9!%%?/9M!#9B8\O2S9nO2S9oQ!#9B']!#9B1]!sm,Of]!#98,]!t10O!#982^O2S9pQ!#98CbO2S9q!#3<-r!#98/r!#98:dO!#Pu39s!#92o!#y2'!#8l$tQ2rQ!#x{,!#8SFuQ!#8S/?f0Q9Z!#6S%?!#8A&v!#z,-!#8A0wf0fdQ1A!#8Az?Q1AQ!#7N$KQ98!#4T-x!#8'+!sL$1KfX!wm/yO2S9zQ!#8-X!#\;+LQ1KfY!t#/{O2S9|!#V#$}!#\>b9|!#8N=!#8K%X!#k?@YO2S9~O2S:0!#\HL9!%A3&S:1!#8/6}!#\':7|!#7o&:2!#7oMg02bHS:3Q9yfWQ9e!#8t3zO2S:4!w$$:!&cN-LQ!x8$:6O2Q1\!vZ0:6!#[v/!#8y'X!#8y3X!#8y&:7!#8y;X!#8y$X!#8yKXfX!#8y%X!#8y2IO4S:8Q:7!#8|0~O1S:9Q2Qf[!#Y,4~!},&l!#6g$!#9+,::!#9+B:9Q22!t-$!#9+J~Q9~!#9+&~!#9+&[!#9+'[!#9+E[!tz'!#9+'[!#9+'TO4S:;Q::Q27f\!#9/-\!xQ%<!#920nO2S:=!#950n!#7d+oQ9n!#95-n!#8&/o!#8&'S:>!#98/]O2S:?O2S:@Q!#98'^O2S:A!#9;/^!ss,pf^!#9;,^!t70p!t7-B!yq&_O2S:CQ!#9>:!#JU&:D!#9#&S!#9#:e!#9#4:E!#9#0S:F!wR'!#9&=!$5I8!%$L,!#Y#\!#K='9UO3S:G!$52&:H!sdA:G!$6:/O7!$3aHS:I!uf&!%%g$!va&Z!#<m$9Zf2O!#[s-!#:7+:J!%%m$ef_!$|'A!#:9Sf>g02d5S:K!}v'@Q1;Q:5O!&i;$Q!#Yp$:4!%#s$:LO2g02dNS:Mp-0Q:Kg02eHS:N!se0!#5e1!#;?%{O2S:OO2S:!$Av$!t01P!t0&Qf0!z`'{Q1AO3S:RQ:Rg01QLS:S!tD$RO2S:TO9i2b5lemm!&dS$bg02f9S:UQ:4O1Q:KQ:L!vx$z!{^$O2Q!u''Q:NQ:QQ1DQ:!%4=$f0Q!t4$Q:TO9!ss+gmS:V!#7v&Q!#5Y$!~f0!~W+:=Q:>Q!}N%:AQ:BQ!|T;:DQ:F!&XJ0!$AB1N!s+$PQ2!zS$WQ2M!$A/%S:X!sS&:X!$A;+O3!%2Q1!%2G$\O4!&By}!&au$!&1o%2S:Y!#C-'u!&_YD!$>t+g02hM!tSU9t!$7YM9V!%8E/O7S:Z!$>KO>!s+$?!wz01CQ8Mf3O2Q8OQ:K!~%$?f2Q1Kf3!#B<,:[!{K%!#6r&:[f2O3O2S:\!$=N?!&]#%f0Q1xQ1LfeQ1Af\f_O6!~\qO2!~,$i!#GY&9y!}$$!~&'JQ:6Q!'$U'g02iKS:]Q11!#eE2XO2S:!#WS-:_!#8A%`!#eN$:a!st$`!st$S:bg02igS:c!s9$M!y`+1S:d!|vj!#k,C!#jnJ:dO2!#KLA!#7p%:d!#j+>S:e!weT3O4!yP'bQ:a!#JB+J!wE0Y!#<Z5f!w1&!%9d&11!#w[$3S:h!xN,!#J2'[!#\t-S:i!sd&j!sY$!#{F$!#Wj&!t^%g!y&&1j^S:k!so,Z!#]e0!yS$!'/i%Q1!#d$$S:lO1S:m!sq'iQ1Kg01k?S:nQ1Ng01k\S:oQ!tT&O2Q:j!#Nk%!%:U$l9S:p!sE'!#B?%!t~%q!#<F+!uT/\!uT1r!sT&s!sd%:s!t6&!t/'2kPS:tQ!sN&!t/$!u0$2S:u!#BE&N!t/0]!t/1v!t/&w!#=q$:!%YJ$!t/-l7S:xQ!sN&Q:!#F}%Q:o!sy,!%7n0:y!}?,!sl,]S:zQ!sA'!sl+!tg/_!sl1{!sQ&{!sl'Q:oQ!s<'!sa2!%il/S:|!sK+:kQ1JQ!#hJ'!sw$m!tJ,!#VQ%S:}Q1KQ!xA$!t4$}!x<'1J!s3,!tV,p!s;'Q!x429T!vl&~!wu&~!wu0Q:t!sI'Q!we29!xG%S;0!wN%;0!wN0Q:x!sI'!wI0:E!w23Q:z!s<+!w,0!};-f!};5;1!sY%;1!w5/!s<'!si5g!si4!w:0!sM'h!sM6!|q'7P!|q%;2O1S;!#7p'!sa'i!sa/S;4!wh&7P!tg$4!ss$!wh%!s3+!wh/!s;&!}%&!uZ%5!}%4!t8$j!t81!#R;$S;7!sd%;7!t+&!x2,!sI&Q1F!u;&2S;8!x=&7P!t&0k!t&19!t&&:!xT&:!xT4!sI&Q;2!|w1!st$lO2S;!'8]-;<!tX&!xn0!s<'!sj+!t`/m!t`1!#~{$S;>Q;=!xi0!$#<&!sd1nO2S;?!yT4@!xg'!',~%;A!#6I,Y!xV&BO!#^-'W!x<&1Y!uV$!s\'CO2Q1Z!x7,S;DQ:p!sF,EQ60Q1w!sC'FQ:t!sC,G!xZ$!$&>&C!s4'!#Kz%1Z!w10S;HQ:x!sc,IQ;B!tk&;C!vm-S;JQ:z!sN,K!sN,1ZQ1W!sN,L!s_$!s=%!{k+LfvO2S;M!#4%2!sA$wO2S;NQ!#4$-;N!#4$,!s3+!{>0N!#4$7!sx%xO2S;O!#3P%!z`&;P!#423!sI&Q!#8q6fyO2S;Q!sj&R!zf&R!zf5Q!#4<4!sg%zO2S;S!#4F6!s<'!#8M3f{O2S;!#5p%;T!zF0T!#41/!sT$|O!#3t+!#\k'}!#\k3}O!#\k%;U!#\k;}O1Q22!s,%!#\kG}f}!#\k%}!#\k2nO4Q;U!$6y5~O2S;VO1S;WQ2Qp+01A!#\u3;VO!#\u%!sF&!#:q,3S;X!#\xB;WQ22Q;!$'XKQ;VQ;!$'Z%!tK$O<!tj,!#\{$!tw'!#\~A!sM$!u--!#]+&!se'!#]/$yO4Q;XQ27p+01B!#]/,!s6&!$%l6!sA%2S;!$5~1Q;!$6#1!s7$S;ZQ;!$6%,Q;!$6&/;!~_$!#oS3p+01C!s;%!#]>%p+01D!t?1!s9'!tA-!s9&S;[!s0%!tE+!s5$!tG0[!tG2p+0!sE%1!$n94!wz'!s%:2HQ2Ig02mCS;\!#T43!$nY'!s%-8@O1S;]O1S;^O1S;_O1S;`O1S;aO2S;bO3!sm9;`O2S;c!sE,!s<%^O2S;d!s:1]O2S;e!sg,8AO3!s$'Q!tu,!tl';aO1S;fO2S;g!sB&;b!tS3;dO3S;h!sF'eQ!'<8$!#VB$!#V~'U!#Vp,;i!w$$!#Vk'!%b<2!s+/!'<A%4!%bR%9O2O4f2!%bf/7O2f:!%bc+!'<Y$!sj/!sL$6O2f5!s2&:!sl$3!sF08!sl3O4S;j!#X<C^!#X<X!%xa'NO2S;k!#aZ&;l!#b_e!#Y>%6O2S;!%hf+!$t?8<O6O7O8S;n!$rmC!s=8g0200S;o!tzV!$>V$PO2S;p!';c/O6!tZ,!$26D!#eE%!uj$3xO2S;qQ2lO3Q9UO3!$2''g02moS;rQ11Q;p!sU&50O2O3!s3'JO2S;s!$2@'O8S;t!v3YQ!v-W;k!u{2S;u!u~I;s!$4b+!uX&k!v/'Y!uX-1!~p$v!uX0w!uX[!zgD3K!xnBmQ2iQ!{a+O7O8!tZ[u!yFO;qQ9V!y0-!vQ4y!vQ%m!vF0x!tjD!wh@v!xJ0S;y!suC!yXXm!yX4z!$}{Z!#348=O6!xCBlQ2iQ!#f7'O7S;{!wcI2!u31S;|!'EN$!s$,!#e1Li2c4__x!$|J$ci2d4__x5!s4$di2e4__x!%n?$ei2f4__x7!s4$fi2g4__x8!s4$gi2h4__x!#l#$hi2i5__x1!#B{$!'=X$!$}g&!#>MF!#I{,f4O2S;}f;!#LP+~Q;2Q5n!#Gr%!#K@+Kf6f3O!#TG-!#Sa&f;O2f9!#N>,<0Q:l!sj+S<!#`-&:!#K|'f;O2S<2f8!#Km-!te$;}Q1Ff4!#KD0<!$@F,9!tY$!#ZY-Q1KQ<!%#n$!tP+3!tA,EO3S<!#bE%f!$Sn$!tj-5Q1CfBQ1Ff8!u:$!#B^%f8!#KL,!s+P!#i_6c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$!'bB$!%$_%f!&56$Ep+01IO2Q1Ff;!#=7$<6fJfQfIfXfPQ1Lf;!#Ed%IfWf@fOfVf\f]f^p+0!#E|&!#e{$Bi2j!$P{%7!s7$ji2k!s7&!%%Q$ki2l3z2!#kH$li2m3H!s3&mi2n3z25!s3$ni2o3H!s3&o!#fX9oi2p2r!#wq$pi2q2q!s2%qi2r3H24!s3$ri2s3H!$RZ%si2t3H!'2k%ti2u3H!'G%%ui2v3H!'GG%vi2w2r!sL%wi2x2q!s2%x!s+$!#hC$Gi2y3H1!u]%yi2z3H1!u?%zi2{3H1!u2%{i2|2r!t2%|i2}2q!s2%}i2~3H1!tr%~i303H1!tr$30i313H1!t@$31i323H1!sZ$32i333H1!tr$33i342!'4P$34i352q!s2%5i362H9!s2$6i372H!w?$37i382H!t}$38i392H!t|$39i3:2H!t{$3:i3;1r!s1$;i3<1q!s1$<i3=2H!tx$3=i3>2H!tw%>i3?2H!tv%?i3@2H!tu%@pB!%~?$012`Q7OQ:fQ7MO2f0!#q/%Tf2O1O3O;Q9g!s;,!#Zg+WO2S<7!#[P,<8!sM,!s+$`!s24`!tC0!#{S$8z!%}y$!$fQ:91!%~v-!$eb192!&#U-!$eO-93!&#U08~Q!$Xl,9C!s^%6\Q6]Q9EQ1IQ9F!%{P49_O2S<9Q!%zs;<7!&@N$<:O2S<;!t?&OS<<!%iP29_!%yo&<<g02nRQ!$Ky+!vd+!#cK,9^!t$&=!sd&!#T},!uf&<!&=_$=!u%$i!t9,:!sa%O2S<>O!%GX0<!'gK&<Q<;Q<;!&oJ%<8!t,,!x[/!$73'@Q1;Q<9!%|+/!uH'!%jm&<9Q6fO3S<?Q4yQ<9!%{v3<?!sx&<=!vm$!%{~V!sg&8O2S<@O2S<A!$<wb<8!#c/$!$<w>V!$<w:9!tW$B!$<m'S<C!$NAO9x!tA%!$r&:<A!$r&I!so$!#;J$!%Q$'<D!$=:&q!%[UY]!%$M5!s8%5JO1O1S<!&fH3S<F!s95G!%$]%<GO2O3S<H!%mj/!%Zp-!sd$!%$b+!sA0!&f\&6`O4S<I!&r26!s+5!yO'!{`$!yA;!w|'<DO4S<J!%399!%$T,<KO2S<L!%$CE<HO2S<M!},%!%$C+qO2Q<M!%$C2<H!%$C@!uk$O4O2S<N!sx&^Q4a!s^%<N!%39Zl!|R]:a!|B59dQ9fO4S<O!{r/!$VN7!sq0_!sq%!{V&!$V,$S<P!{'&!w4;O!%lS0<@!%{=$<;!%1@0!xD&!sl9!%1@B]!{w:!%<&3!s_04Q7!{n2Q!s3/RO1!s$AS<S!|F'S!|F%TQ5Hg02o5!%vq5!sv$!%d]/18O!sF/Q!sF,!&oS4!t~&2!tP3U!%2\%<U!tP%VO4S<W!}1&!vr&!&oW%2ogS<X!$~1%<BQ1\O3O1S<YQ1dQ8n!%1h1<Z!|KGTO2S<[!|K2<LO2Q<[!|K4T!|KBW!|K+\!|K0TO1Q<\!%1h;!#3aD>!#3a>!{k&!{-'!%1aI<Y!%1=%<L!%1V+<V!%1V,<L!%1V6<ZQ5\Q<YQ<KQ1cQ8m!%1V%<!#kq&1cO2Q8uO9O4Q<YQ!%1K-!x'+9e!x'&!%1P0!sF+!#:Z%JO2!sN/!%11d[O2S<]!#@K%O2!#=pb1KQ<!$-+,S<^!#>$DZ!#>$;LO2S<_O!%19Z9L!$Wj,<`!#>5@!#@z/^!#5m/!sJ&!#>E9!t#$!#>E0!%1I1!}B6!%1I;3A2K1pB113A!%1H'!xs+:0!~@+a!%0y%!yw%!#Ul+=!s6-!$Fm&\O2S<bO3S<cdS<dQ<c!#Ik%<b!#I4+<X!%1A29n!#FO$e!%g7$S<f!%0q1!t4%!#J:,!sj/!w~$!#Gg+1S<g!%1$-<e!tI2f0!sT1!&p&19nQ5iQ9nQ7~Q9n!#y9+\!#y9,9N!#y2$<i!#y2;\O1Q22!s,%!#y2G\f\!#y2%\!#y22MO4Q<i!#y2/:?O1S<jQ2Qf_!#Jz,:@!||$lf_!#xr1<k!#xrB<jQ22!s~$!#xrI:?Q:!&_3&:?!$Vl&_!$Vl'_O1O!$VlB_!tz'!$Vl'_O!#xc&XO4Q<kQ27f`!$Vi-`O!${K8`O2S<l!#xZ1!s7$1!#xZ,<lO2S<mQ<l!#xZ,<l!#w9-<m!#xZ7faO2S<nO2S<!$i/,b!$i/1b!t>1fbO2S<pfb!$V|,b!t;0p!t;2fcO2S<q!t0$!%ggE!%fxO!%dpD!%cOfQ8J!$KWG8J!%byk!s+$!%bq68LQ!%b,-8!$-u%8P!%alhhQ1Af_fb!%alpS<r!#5?19n!#4a0s!&~Q%30ES<t!sQ0:!%68-<uO1S<v!&no'!%@0%!{5$!%7N0<w!#YI%1!#g5%2zQ<u!$W1$<x!t0,<wO1S<y!#61%1000g030`Q<uO1f0O4Q<x!#Yo$f0!t6&_O2S<z!#7j'1O3S<{!$7g+!sA,O3S<|O!$1',`!$1'3`O!$1'%<}!#6w;`!#6w$`!#6wK`f`!#6w%`!#6w2QO4S<~Q<}!#6z/<nO1S=0Q2Qfc!#6z,<!$4R$lfc!#6z1=1!#6zB=0Q22!s~$!#6zI<nQ<n!#63%<n!#6z&c!#6z'c!#6zEc!tz'!#6z'c!#6z'\O4S=2Q=1Q27fd!#6}-d!yE$=3!#7$5dO2S=4O2S=5!#7'/=4!#7'1!sK%6Q=4!#7',=4!#5n-=6!#5n'S=7!#7-/eO2S=8O2S=9Q!#7-'fO2S=:!#71/f!#711!sI$;ff!#71,f!tA0;!tA-<!s[&gO2S=!sE$!&h>J!%2BP9W!#~t0Q9XQ5}!%1kO!tV&!ua&KQ9!$Qz,!s6$\!#HC$3!#57-f0fl!+Ph$=>!#4jj!tQ,:|!tQ2?!tQ&!%1/,K!$Mu%a!#44,=?O2S=@!sc/!$x7<!%0_L:}!#J5?aO2S=A!#J88!z1%bO2S=BO2S=C!#JB%S=D!#JET=B!#JE,=E!#JE,S=F!#JHA9r!#JHM!t&$!#JH+S=G!#JK,!+2[<!#G&$!#7#+a!#7#3a!#7#&=H!#7#;a!#7#$a!#7#Kafa!#7#%a!#7#2!u3$IQ=H!#7#/=BO1S=JQ2Qfd!$@z3=BO!$vq&d!#7/2K!#7/CJQ22!t-$!#7/I=B!xD$5Q11!tH$!#7/$d!#7/'d!#7/Ed!tz'!#7/'d!#7/']O4S=LQ=KQ27fe!#7/-e!y\%M!#7//!#5n$N!#6}0!%Pw+=9Q=!%Pl-=!%Pl/=!%Pl+S=O!#6r/fO2S=PO2S=QQ!#6r'gO2S=R!#6r/g!ss,=fg!#6h,g!t70!&/_,=S!yq&hO2S=TQ!#6h79YQ9]f0fm!%?-D!#4^T=@Q9Q!%>R4!&nF,S=UO2S=!+$R$!#XWbQ1Kfc!t&/WO2S=!%-c,O!#XlD!%>@'bO2S=Y!#4i>cO2S=ZO2S=[!#4i'\!#4iUZ!#4i-]O!#X06!%>6F!sa$!#Wj7!#4ELb!#4E,<p!#4>%^!#4>;b!#4>$b!#4>Kbfb!#4>%b!#4>2SO4S=_Q=^!#4>0ZO1S=`Q2Q!}L$!#4>1!%68&!}i$!#4>0a!#4>C`Q22!t-$!#4>JZ!wq$!#4>$Z!#4>&e!#4>'e!#4>Ee!tz'!#4>'!#3r%bO<O<f^O4S=cQ=aQ27ff!#4A-f!sM%d!#4A0PO2S=e!#4A0P!~j,QQ=P!#4A-P!#30/!'/>,=f!#4A/gO2S=!s'$hQ!#4A'hO2S=i!#4A/h!ss,Tfh!#4A,h!t70T!t7-j!#4A%iO2S=kQ!#4A8uQ9wf0fn!%;-D!%;$Z!#3|$lQ=E!%:s1!#39$mQ!#4=jd!#4'-S=n!#4:O!s+0!#f$6=n!#epDc!#ep:=4!sY%!#em3!%:?7!s`0n!#Ag/!%:6/!#3rBfdQ=WfbQ=[!#4n3mO2S=o!{O%p!u^1X!u^/S=qQ!'@2'1>Q=mO1S=rfe!~}3!sw$s!|t'!&I0C=rQ=s!~kKmQ=m!~k'mO2O<!~:,=b!'@=-c!#6Q-q!#6Q%t!#6Q;c!#6Q$c!#6QKcfc!#6Q%c!#6Q2TO4S=uQ=t!#6Q04O1S=vQ2Qff!#6Q,=6!#6I%f!#6I2w!vWDvQ22!s~$!v\K!s%$!v\&4!#6I&f!#6I'f!#6IEf!tz'!#6I'f!#Ca'_O4S=xQ=wQ27fg!#6F-g!yu%y!#Sj4Q1Kfg!#>{-zO2S={!#c|1={O!#Sw1{O2S=|Q={!#6h-{!#5W/|!#c|7Q1Kfh!t?/}!sH%1!#UP/iO2S=~!tT3~!tT3~O2S>0Q=~!tT/~!tT/>0!tT8fj!tD0fk!#eL1k!t81fkO2S>1fk!#8<,k!t501!t52flO!%oA8!&E}6!s%'!%3w1!$\?-8B!$\;$VO2!sM4d!$\}3e!$^G+TQ2M!$\x$S>2!sf8!$^V%_O2S>3Q>2!t5;e!s/&8A!sy&!&O[1!$^-&!$]_6[Q11f4O2f2!$\M+!$]975!$]9$!sJ+3!$\}-!$\xCc!$OGOx!$QhGj!s2$mQ:YO3S>4!#h''!#iFW>4!%5w1!$Ps88O6!+p}G!ufQ!t:99!$R/Cm!u~0!#\D$:Y!%g1$3S>5!v1b5!v11;|!uqG8F!$W4e9V!tC'!$Uyo:!vpC:YQ2iQ!$bw'!tN/!wOF!%F\'!$UmU!s+$c!s+$!+L[$!#o\H!#4P+<Q1Cf!'\B&4Q1?f3f2O2S>!&^G->!&^G$!'uI$!sZ&!'\D&1Q1?f4Q:[O2S>7!s[/7!#6O,f!#6N-DQ1E!$UY$!sA$7Q1Kf4!#=C-Q1Cf<Q1Ff6!'nf&!sO$5f6!$SPE!$S>B!#qk9!tc$qO!%5<'!#:z&q!#Fj1!tY%!#hK$!sR/fqO2O2f6!s1$Q1lfsO1f8f7f9f;f<fkO!#dt-!%?2/i3B3z!$QM$3!sE%vpB!'R@S!#AX$!#>m/!#>^1=gO2S>8!#<q0!#Z-,hQ=!#Z/,Q=!#Z00h!#Lm+>!&d+0!&qi$>:Q!#<l'iO2S>;!#<o/i!sp,kfi!#<e,i!t40k!t4-!#k$&jO2S>!sE$!#<k%>Q;!$Wk$!#AG%;;!s1+1NO2S>!%S,,;?!$[H/!#tm%!%f4:oO!#uI->?!%,[%!ss$>?!%T0:q!s\1!&,c$S>AO2S>!,3\/!%3c/p!s\1C!%/[%!#FG&>@Q!%39-!s|&O2Q>AO!%&q/!s@$Q25!'v2$O2S>DQ;5e!|T$Q>BQ1FQ>A!sc'5og01nHS>E!tW,r!tW1F!u5&GeQ>G!%+x+sO2S>H!%%x%!%+x0tO2S>IQ!%+x->I!w=&Q1J!s3'S>J!u02IQ1NQ>DQ:q!t}&!w0&J!}=%>J!sk'5oQ!u$&LfuO2S>K!sx&LeQ>LQ;AQ!%0y,Q>DQ60!sx$w!s`'!%/g%>MeQ>M!#5R&!%XZS!$rrWnQ2rQ9U!$g'&>N!$rj-!t69!%YjD!%Y/Fi!%Y/0!'\$P!|~%}!y/+3S>O!$fL+6Y!wt,1Kf!yV0!$%x%>P!+bo$!#7D:!%Y_$zfJftO!$^a$B!sz0y!sz/!&eb%>Q!,Og%epB213!$^$%!s+$!$^L$!uG$3=!s+$>!s+$?p!$]F/!%O48i3!,&,%!$b/$3C!s=$!%Z{NIQ!%Nm'9T!%NH$>RQ:~Q:cQ9TQ:d!#7F?>8Q>9Q!#6@$>;Q><Q!#5F$!%L7`~Q>R!#[^';!#>9$IQ:hO1!%:|,!%E],f!#['/>!%5D$S>!#^6%1!w}$!%Kb'!sg'!%Cp$3O!%9&+Q1Kf!+RX/!#3:1>S!#300S!~C'>T!~}2!%6n&!%K26=zO2S>U!tr&V!y6&V!$l]0:tQ!sI&!%8{7Q=}O2S>W!sk&X!#89$>XQ1!%8|1!sI&!%J]8i!vU1Y!sQ%1!%91/!s<'!%JX7j!sg1Z!sQ%>Z!sg,oQ!s<'!sa2k!w-5!%JU'!%B;'!wD0;>!wD0;>!wD'1J!s3,!wL/!s;&!wL3;@!vT&[!wA&[!wA4!sI&!wA4JQ!#<G%S>\!sk&]!wA&]!wA5\!wA6JQ!#;u%S>^!w58^!w55>A!vv&A!vv0A!vv0JQ!#;E%!vj0KQ>H!w/,!#=>11KQ>!'cV,S>_Q!#=N/_!#<i&1J!s3,!{M0!s;%Q!%IV4>K!s~/!&d\$S>a!w7&a!sr&!{R-!&e#%!%ID4;M!sp/b!sp&c!w<&c!w<5!sI%!%I=2;N!sm/d!vH&!wA1d!s`2!tO&O!s`/e!sJ%>e!wQ0!s<&!sZ,Q!w;311!#>%%;EQ;FQ;GQ;HQ;IQ;JQ;KQ!%FB9!%<u%!{n2!sA+CO2S>f!{{0>f!{{-!s3+!wz0f!{{8!s{+DO2S>g!{C&h!ww&h!|04!sI&!#4K7!%<U%S>!%[h%>j!wt&j!wt5i!|26!sj'FO2S>k!|48k!|45!s]+GO2S>l!|A&l!wn0l!|A0!sW'HO!%FT4!$yl$!$+Q1!$z%'pO2S>m!#gi:!sb'22!s0+!#ekF!sS$!s'$!#e$$!t<&!#gx0yO4Q>m!%Fi4p+01JO2S>nO1S>o!%E$%L!#wX3>nO!%Fl,!+%H2>p!#h8B>oQ22Q>!$<|L>nQ>!$<|&>!$<|&!tJ'!%Fl'!+%NE!sM$!u--!#hD&!se'2O<O<p!z9$4Q>p!%Fo%!+%Z-!s6&!%Fo:MO2S>q!#fg1!s7$!v_0qO2S>rQ>q!#V/-q!#Oq->rQ!#fg6p+0!}R'!%Fo,O!%Fo4!+%W1!s9&S>s!s0%!tE+!s5$!tG0s!tG2p+01!#4+%!%FoWQ!%Fj4;gO!%F73>3O3S>t!#g'2;e!#fo'!%Ef8f!wS%!sS%!%E`&;c!s/&>tQ:W!se,!%E<:!%C\D!%ADD!%>Y\!%Chf;v!$OzG;v!%<QS!%>OD!%;QD!#PH9;y!#OsD!#Q'WjQ!#bu%l!$D%$!#Q6'!t>F!%;gC!%:^,!uN;|O6!%:J2!#c]_!+NW$f!s+$g!s+$h!s+$!%9kT;~Q<0!%9q/8O2Q1Ff8!#=50!%8{';!#>Z'f<!%9V0Q<3Q<4!%7j+>u!#3x&?f8f7O!#Ru+!%87+Q>uQ1CfCQ1Ff9f!&qL$<5!sB%!s+V!%83sTO2Q!%8%:T!%8%%UfVf]f^fcp+0!#>;$NO!#SV$!#cE$j!s+$k!s+$l!s+$m!s+$n!s+$!%7Q;!s+$!,]s$!+S]$!,VP$s!s+$!,]|$u!s+$!#dM$w!s+$!%6n/!s+$y!s+$z!s+${!s+$!z1%}!s+$~pB213!#eC$!%61%!s+$!%4^$!#UU$!%5@$!%5R$!#Vb:;!s+$<!s+$!#Vn=!%56&9s!%562=O1O9Q=]!%/W,9r!%5A09PQ1q!s[/!t&$A!s23!s+/!tB%3AQ!$YF%a!%3p$!$jH;f!%551!zn%!$i~-g!%5:-!$ia/!+6I19nQ!$\E-s!tH&!$\''v!s7%!s4&w!$[#,!s:'u!+K@$>v!s7'y!$[y,g031A!$[L+>v!&gx$Q<{Q<|Q!$Y:$!$VO/!$V@'=5Q=7Q!$Tz$=:Q=<Q!$Sv:9YQ9]Q!$Qfs:|Q9@!vb+=@!vb$!$6U]9q!%6`&>w!$CPF=AQ!$P[2!$Ot-!$B4$!$O$/!&XnC!$MI$!$JV/!$JG'=NQ=OQ!$I>$=RQ=SQ!$HD;!$;%%m!$;%}?!#Hy$<n!&P\-!wQ'l!wQdR!$yf_=q!$:L2=YQ!$Gd2!$:#DX!tN%!$:#6!x8D:3Q=UfaQ=C!$:$3lO2S>x!#Ta$yQ>w!&Lw2=V!#TE$!&Lw%!$F5$!$C?/!$C0'=eQ=fQ!$B#$=iQ=jQ!$A,::IQ!&A|&nfhO!+?%lHQ!&Aq1>yO!&@g/>x!$h\$>zO!&?g0!s[/=p!s[1=o!s[&{!&AD'=W!&AD$>|Q>|Q!&A?$>|O2S>}!&@A&Q:UQ>x!&A1$>zQ1D!zI$!&A14>{!sB$m!sB$f0Q!sy%!sn/V!wp'!wEi!#Av+!#p+T!$qBC!#E],!$'#Y8DQ8G!sd-!&>_Q!&>Y-!wq$9v!#C%,1Cf3Q8NO2Q!&>3A?!#~n'nO2fnQ1Af>fhO5!zik!|\]>!#gO+!#vH$ZO2Q>!#zR1LQ1Kfl!#g`3!#{i2!$:G8!y4\>N!xb]!,}/0c!z<U:G!$08/Q2u!$x[Y!uz/>O!yI%6X!#V|%!#V=$Pf3O3f5!$xIH!#3;'!wb/o!#lD5EO!,x:&oO2Q1Afof?fi!&E=s;Q=E!#Eh-Q!#ESVn0112O01!%8c$f0!+Z$$3Ai3D2b!#HI$DOBOBi3E3sf!u#$3!u,%!%TcA!t#9!sJ%!sy%!sr%!s-;i3F3HN!t\%!v$%!+VH;!t9:Y!t9;i3G2R!wH$3Gi3H1!vu$3Hi3I2Hn!v5$I!t#$O!+Tv$!+Tt'1012!,`r%!t/$[!s+$J!sR$K!s+$L!s+$M!s+$!,{ZAi3J2IH!t<$!sh%5f0O!%fq$5o").
Qed.

  (* [comment removed for export] *)
  Lemma memchr_body :
    evt psegs POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 0x27d8c) fc None m (seg_rom psegs)).
  Proof.
    pose proof A_bound as AB. pose proof (zr_word a1) as R1. unfold inr64 in R1.
    zstep. replace (Z.land (bv_unsigned a1) 255) with c.
    2:{ change 255%Z with (2^8 - 1)%Z. rewrite zb_land_mask by lia. reflexivity. }
    zstep. zstep. zstep. if_cases Kal; zify_cond Kal.
    - (* [comment removed for export] *)
      eapply evt_eq.
      2:{ apply (memchr_mid 0 t0 (Z_to_bv 64 (Z.land A 7)) (Z_to_bv 64 (Z.b2z (0 <? n)%Z)) a5 a6 a7); try lia.
          - apply NOB_0. - rewrite b2z_word_zero_iff, Z.ltb_ge. lia.
          - right. revert Kal. zb_masks. intros Kal. rewrite Z.add_0_r. exact Kal. }
      unfold mkR. rewrite Z_to_bv_plus0, Z.sub_0_r, Z_to_bv_bv_unsigned. reflexivity.
    - zstep. if_cases K0; zify_cond K0.
      + (* [comment removed for export] *)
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
        F (Z_to_bv 64 0x27d8c) fc None m (seg_rom psegs)).
Proof. intros until buf. intros BUF OK MI. apply memchr_body; assumption. Qed.
