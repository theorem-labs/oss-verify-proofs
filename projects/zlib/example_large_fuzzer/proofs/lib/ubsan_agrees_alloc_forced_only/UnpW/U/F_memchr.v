(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import StrFun.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_memchr () := KReplay.lz_vm "#$\TI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!tm>Z01C!uV@;bv_unsignedC;9OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW1U8F_memchr!sz&3NOB!t9~!t9/7A_bound!v\<3ad!sC=6of_natC!w\19Datatypes6length!t'=pow!wb@2!xD>t!te=moduloC!yC78eq_ind_rC9!w#q6Common8PropExec6v_addi!ysA7Z_to_bv!v@=sub!siA9bv_!z\%!|PG1K!~'D!{vBD!u%&_obligation_1!}N82eq!~x/!s@21!uj<7add_0!whu3Lib4StepD!~-'_!uB'addC4ELinuxProcessSemantics5Riscv3Sem5alu64K!sN@5Instr5aluop01!szA7Prelude4sext!zM~!zM$8alu!zO%!vtv8StepFast;sf_evt_stepC:!#4pu3Lib5Image5usegs!t3x!#5},;!s,%_post!vXw5Frame3mkRK!#6C;option02!y9~!y9$7seg_rom!{HHinstr08!v2w6MState2MSK!|NItree02!sSO1!w4D!#5%2!sH50!~<;?!s<2>!tO$!sE+:fetch_word!t2<4bool!#6;3!sF32!tPZ8is_ecall!tN=prod00I!xxM!tz>!sr$!#5bBDecodeC:d!s-$_any!#4W~t8sf_congTK!vaY>machine_result01I!snY=!sn'state00!}2N5!sRG;branch_cond!#:-J6bv_eqb!wF~!wF,1!#<eD2w0!#?x@6!#=W%!t~~t<sf_!vi&pc!#@#wExec3evt!~RB!#Am<3eqb!#Fq76!#Fq$!u+w7ZBridgeBinr64!#M>'_lit!t=~e6zr!t1$!v%24Znat5Nat2Z9is_nonnegC4!sK&9micromega9SatDivModCZ_mod!sP&!sW'!w#;>pow_po!t#'!#Fr74True!#QC=:pow!sf&!xW=list02I!u/5:ZM!s1';!t#%!vw$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!#=K<!sF%!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKin!#?==uni!t\?4kind!wX8!t|35!sJF3!sJF4K!ulL!te77EnvRing5PExpr!{BF3Op2!u38!sp27!sIE!zK>!w,$1!t[I3!t8E4!x^<8B!v<&!sH6!|S-CZ!sT$Checker_sound!sXA=!sX0!sR6!{C&4fi!#\'=6eqb_eq!#=UEnd!sKEnot!#>lF1!#KZ}6ret!#>?zStep@!#W7&lit_self!#OZ~Exec9b_addsext!#EPM4!tds4Spec6StrFun:!#Sx%res!#@\+7Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=impl!#IhJ<MemImageType7Segment00!tp?@r!uS,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;'!#KzF5bvmapI!#UYM0!u+E<eq!u[O8symmetry!t$IS!sT%ic!#lY~!#lY,8res_none!#:6H1!#LT{8evt_d!tW$!#<//!#gB&x0!#gv:x00!#_k|5munch!#`s}ivl!u4~wmono!t-w3Mem7mem_inv!t-{8bytes_at!y%83a!#Wc$!sA7no!#rf<7eqb_neq!|o~!|o/!#gR&tail!#AI<to!#v1$!}:4;Zify!~~&;rew_iff_rev!#ID;3nat!#Py=3max!t5B5mkrel!vw87iff_sym!#Sj=7inj_iff!t3Eapp!sK68ZifyInst@!#y=$_!v9%_eq!uJ<8max_spec!#3#8or!v->7div_mo!#{1=mu!w~=3di!#wL<=mod_pos!#|:$!ww<:comparison!#d^=!sL/2!{v8!#Vc$!#7Gw9LiaTuning9zify!#7M%!x%4!#O,27!wV85Fals!#<X/!ua27nat_i!#KR7!yX/7!{t&!#:WC!#W7%4!#Mi=3Pol!#Ny-!$#[5!#QnF6!#=K~!#=K0adable!vA+5Lists4List9nth_erro!#{qw3Arr<!t0+_l!$'m25Peano2lt!tK{9u8ro_read!#9mz2wa!#56=6inj_l!#bD>8inj_succ!#q?Y=ov!uV$_bytes!#~lIzext!#S3@:bv_extract!{O>N!#l~<!u,36BvBase@le!tx%_to_wor!w^|3zxb!t&{Azext!v='!uE$!t8w!#mO/load_goal!#SjM6!sRHmsiz!#8Xy!u8+?sf_install!u@$I!#YzC4cor!#tzC!sO,!#tEI9bvmap_set!ue~st7sf_refl!#:S;3fs!$:P<3s!#pw~ge5zr_bv!#>zG3!#C^79False_!#`D/N!#@\'Nat1N2le!u9~e:zr_mod_any!#<3~!#<3,5NOB_S!uJs!$=G6ndi!#DS;4la!y2y!#bz%A!#v|-_wrap!$9aM:!v<~!v<$!$96$n!$96t!wM6sltu!#I?<b2z!sC=ltb!#kVD3!|,~e:!u6%_b2z!x-N5!x-~!x-,sltu!#:bM:!vF~e;zr_lan!$#R$!#3N~!#3N+!#hi&mid!#W38iff!#ca>Mtrans_co_eq_inv_impl!#i%=!#dt4ff_Tran!$H[$!ul~!ul/Ab2z_word_zero_iff!#X'<ltb_g!#P?F9K!#To:2!vy86eq_sym!yg~e<zb!yg%mask!#UA@neg!$RU15!#Wx$PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#w7?!$%>/!#y&E5!u8<9add_assoc!$8OS2!#A-;4neg!$3D85proj1!#Qu'4Bool!s'$=negb_true!#\3/!sG,>!sG$f!#@>$ff".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.  (* [comment removed for export] *)
Open Scope bv_scope.

Definition memchr_entry := 0x2adb4%Z.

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
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ bytes_at usegs m' (bv_unsigned a0) buf.

Section Proofs.
  Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (buf : list byte).
  Hypothesis MI : mem_inv usegs m.
  Hypothesis BUF : bytes_at usegs m (bv_unsigned a0) buf.
  Hypothesis OK : memchr_ok (bv_unsigned a0) (bv_unsigned a1 mod 256) (bv_unsigned a2) buf.
  Let MU : munch [] m m := munch_refl [] m.
  Let WM : wmono usegs m m := wmono_refl usegs m.

  Notation A := (bv_unsigned a0).
  Notation n := (bv_unsigned a2).
  Notation c := ((bv_unsigned a1) mod 256)%Z.
  Notation len := (Z.of_nat (length buf)).
  Notation POST := (memchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 buf m).
  (* [comment removed for export] *)
  Notation ST pc x5 x10 x12 x13 x14 x15 x16 x17 :=
    (MS (mkR ra sp gp tp x5 t1 t2 s0 s1 x10 (Z_to_bv 64 c) x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m (seg_rom usegs)).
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
    evt usegs POST (ST 0x2ae54 x5 (Z_to_bv 64 (A + i)) x12 (Z_to_bv 64 (n - i)) x14 x15 x16 x17).
  Proof.
    induction k as [|k IH]; intros i x5 x12 x14 x15 x16 x17 Hk Hi HN; pose proof A_bound as AB; [lia|].
    destruct (readable i Hi HN) as [b Hn]. pose proof (nth_error_lt _ _ _ Hn).
    pose proof (u8ro_read usegs m A buf i b _ BUF Hn ltac:(lia) eq_refl) as RD.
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
    evt usegs POST (ST 0x2ae4c x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 x15 x16 x17).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_memchr ()) [] "#&#Lp%1p%2p%3p%4p%5p%6p'2g0000S10g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16!s2%7O1S18O1S19O1S1:Q!s%1g002YS1;g0034S1<g003PS1=f6O2Q1<f6g003nS1>Q19p,2a2O2S1?O2O2g004XS1@f7O1g006CQ1;Q1<Q1=Q!sT+0O2S1AO2S1B!sD%g0082S1CQ1Ag008OS1Dg008oQ11Q12Q!u''Ep,3bufO2S1FO1S1G!t=$9Og009lS1H!uk$!uc&IQ1HQ!uX%JO2S1KO2S1L!t=$!t^+?O2S1Mg00:JS1NQ1?Q1KO2O2!sI+g00:f!u-,1O2S1OQ!t7&3!t,$O1S1PO1S1QO2S1RO2S1SQ1NQ1RQ1QO!v6$TO2!v8&;FS1U!v}%;dS1Vg00=KS1WQ19g00>1S1XQ1?f9O2S1YO2S1Zg00>N!uz$!x>&?6S1[!u\+\O1S1]O1S1^g00?[S1_Q1^!u0%@>S1`!s4%O2O3S1aO2S1bO2!tO%A1S1cQ1:f0Q!tO$Q!tJ%:!u&%dO3i201bpB0120S1eQ!u/$!sQ'CQ1YQ1b!vK%!sB%0!s9$0Q!s{$!sN%f!xW$fQ!st%11z!st$1g00AKS1g!sN$ZO2!sY'ZQ1ZO3e!t+'=!vQ$AeS1hQ1YO1O6!tL->!s/$!sc$b!v{&BFS1i!tf+6g00D4S1jg00D\S1kQ!vk$EHS1l!v3$9Q1aO3S1mO3S1ng00F3S1o!tT$^!sA$O6!tg'n!s<$:eO3g00G\S1pg00IES1qg00JjS1rp,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fc!|?$!z<$!|w$!{i%p,1mOGS1sg00LVS1t!tO7f9p,2t1p,2t2!t[,!vc-A!x\'u!s;'!z~$vQ1df8f7f6f5f4!u3Y2t3p,2t4p,2t5p,2t6OOp,1F!t7'!|Q+[!s%$!s2+!s;/[!s;-[!~:/wO1S1xO1!s$1S1yO1S1z!s<02S1{!ve$g00N4S1|Q1:O1S1}p,1mg00NVS1~Q1qO1Q1_!|v$7O1S20!tp$!tj;!u,2!s%%]O1S2!tW%22!td-23O!tw324Q1`Q20Q24!}P$25g00P>S26Q1k!tV'wO1S27!tV'\O1S28O1!s_$!s<$!s~$2O3Q1_!s8&!tQ%9!sI&29!t&%:Q1aO4S2;!sI$5O1S2<g00PjS2=g00RHS2>Q1:Q!s+@g00S5!vY%2?g00SbS2@Q1:!xH%2Q2?O4S2AQ!s;$f6O2S2B!s;$Q!sM+2O2S2C!s{'?!s?+s7!sf+D!sV-gpO2S2E!tY1!s\-3!s\&!s8%Q1vO2!sL43s11!sM&O4S2F!t,-raO2S2G!uf7!se&f4!t00!|J$O2S2H!t[69!u9+I!sV'f9O2S2J!u6<5!sY+K!u9'dO2S2L!sR5t!tX'S2MO4O4O4Q1}!wv=!u6'!t0,N!tE,0O2S2O!t^68!sT+P!w|/!wL$Q!u<<!th,RQ!u18!wm'S2S!u/$!s`+!t#$T!u6>p,2s2!sd+U!vC'u!xV90!sP+V!u5/!wx$W!t-<!zy,X!vS&7O2S2Y!u?6!vl,Z!wJ%O4S2[!#5%7!#3-'z!~L%\!~W,]O2S2^p,2fcQ!#42$Q!#4,%O7Q1gg00TDS2_Q11Q20O1S2`O1S2aQ2@Q2`Q25O2S2b!#;x$2ag00TfS2cQ1qQ1{O2Q2bO3d!sm%UhS2dg00VHS2eO2S2f!sZ$!s9$hS2gQ25O1Q2e!sW%Q2_g00Whg00XHS2hQ1!y>$iO1S2j!tK$ig00Y4S2kQ!sD$Q2;Q2<O4O2S2l!t^&jg00YTS2m!t&&lO3dg00ZES2nQ!#E+&[kS2og00]3S2pQ2=!{,=!s+%AQ2Y!}<&CQ!#3#$EQ2FO4S2qQ!}v3NQ2HQ2IO4S2r!x>&:O2S2s!sG'!|y&f!uT$tQ!|]K!#4y&OQ!|'%!{v+R!zT'!#Aw,;O2O2S2uO2S2vQ!{]'!{P2U!s_1CQ1A!s_%O2Q!{$%!zs+!zX'8O2S2wQ!z='S2xO4!z=$!yf;O2i221tpB0122Q1jQ1kQ1dQ1mO3Q1df0O5Q1p!yR$sQ!{0&!sq9Q1_Q!#;X53!s59!#;C-!#;@4y!#;@&y!#:<$zg00^:g00^fQ2:!#:j&=!#;,&!#F8$2{!#;[%28O1S2|Q1HQ2!su$}!sO$|Q2}!sO%~O4S30Q2<!yq$!uK&d!z9%_XS31!w5$d!w>'=O2S32O3S33!}|7!#>%'y!u5&34!u@+35O2S36!#@^5!~N-37O2S38n010!s#$20000S39!~_<Q!~J,zO2S3:!~J'Q!~E%2^O2Q3:O3dQ!~0'Q2gQ2z!~'0!}i&Q!}d+!v1$!}d$3;!}d'Q2m!s^%3;!}_%`E!z-$oQ!}O6!|z/rQ!|_0v!|U1!zT&f0!zS=31y!zS$3!wa%Q!w\'g00akS3<O3g00bPS3=Q19Q2^Q1lQ2|!s2$~O3O3Q!s?,!wC$2<O2O3!w'-101Q39g00c5Q33Q2]Q35Q37!y,$|Q2~Q1g!v4$5O2!s1'7O2O9O4!sU$!vc%df0!vI&d!tp&2uQ32O3f0O!sK%!sA-!~_/=!}|$!sP'g00d_S3>!|w'!#5HFs!#5H7Q!#@=;w!sV&!#5S$!#36%!{B$?!wo-!#4X3>O2O2S3@O2S3A!#5cKJ!#5c<3A!#5FN>!#5F@;O2!#5C'!#5@&dQ1:f1Q36Q!|c3!z+:3i241KpB1124f1!wy<<!wy+S3Bg00f<S3CO3!y3&1=!#QZ%0!#Wl'Q3!vY$DO3S3EdS3FQ3E!#Rd%3D!#Rd%2dg00f\S3G!#Qe&!t@-?O2S3H!wG%If0O2S3JQ3CO3!#S%$f1Q1=f0!#Q9$2dQ!sj+3@O2!#4f%K!sV$g00g9S3L!tI$I!tI+Q3Gf!u0%S3M!t#/0Q3Hg00gU!s-%iD!s-%jgQ1FO1S3N!#Xk&GO2S3Og00kLQ1OQ1QO2S3P!sD'OO2!s1'QO2Q1SpB1000!s+%S3Qg00l=Q1IQ1JO2S3RQ1N!sS$I!s^,JO2!s<'KO2!sf1S!sK'IO2S3Tg00leS3Ug00mA!s|%f1!uI$000i252Ha!uU$5S3VQ3TQ3U!sf'!t$/!sF$Wp-0!s%+!vM$0g00meg00nES3Xg00o1g00o]S3Y!sC$10FS3Z!s1&oS3[Q!s%$g011NS3\!#87$]O1O2Q!sX$Q!sS$Q3]O2!s1'\O2O3O3g011mO2g012YS3^Q3XO1!s<$39S3_!s5$g01!tE'47S3`Q10f2O2f1g014UQ10O1O4S3ag0153S3b!s8$g015QS3cg0165S3d!s;'6`S3eg017?S3fQ3fg017_S3gg018?S3hQ!sQ&Q3eQ!sG$Q!sB%cS3i!sB7f4O6S3jQ!s`9Q!s[:5O6!sX<!soP6O6g019GS3k!u0:9kS3l!v\%:VS3m!xN$4O2S3ng01;9S3og01;`!sI%<CS3p!sI$!zT$9O3S3qO4g01<fS3rO7O7!tY;7O6O7!sG$1|Q3fO1Q3c!uXP!u88Q!u3$Q!tc&!}r$sg01=FS3tQ!uD&!#XT%2S3uO4Q3rO7!ssBuQ3tQ3n!sS&!u$/!tiWsQ3tg01=mS3v!s7$nQ3uO3S3w!t\IwQ3oQ3q!t\+O8O8g01>P!s[,gO2S3xg01?2f0f2!#<{$Q3C!#<|&g01?df!{}$Q3CO3dg01@P!vQ%f1O3O4S3yi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x2!s4$:i2;4__p!sB%;i2<4__p!sB%<i2=4__p!#6[$=i2>4__p4!s4$>!#3o4Q1;f2Q1;f3!#hV$f4Q1Nf0!#hD%f5!#;W%!#hL&f2O2S3zQ1<f2f1!sA0Q1Xf2f3O2S3{!#6E$3{!sm&!#6G-pB1129!s+$:!s+$;!s+$<!s+$=!s+$>f0Q1TQ1MQ1LQ1BfDQ1?f;f=O8i2?7__arith!vC$?i2@7__sat18!s7$@i2A!s7&9!s7$Ai2B!s7%20!s7$Bi2C4cstr!s4$C!#;5$|!#:t-3H!{O&}!x:$!vF+!#:d+1!#;d$~!sF&cQ10!v,$3S4!#8}&41!s>&1f0O3S4!#C='G!vW%S43!sd$S44!sX%Q44!sX&3f2O3S45!s>%g01@o!t@%f1n20!#?I&12!s-%0i2D1m!xM$Di2E1n!s1$E!u+&41!vp$D!s+$Ef0!#>%%AO2S46!z[&S47!#?1%!s9$O3S48!#jy&VQ3<Q!#kg%Q!#kb&32!#=Q%0S49!#kK3=!#kK&49Q!#jo$32!#@;%:Q3!#@a$e!sV,3D!#k{'i!sc+6!#P&%3<Q1mO3S4:Q1o!s4$!#i~14!sy$1:eO3!#PH,!#DY:!s+%!#aI&?O2S4;!#FVP3?!#FV6BO2S4<!sL'!#FV6CO2S4=!z'$4>!#FV'S4?!#^uG>!#[/&4@!#Fc74>!#Fc%S4A!#FfGC!#Ff@@O2S4BQ2ZO4S4C!#Fl,36!#T;M!s/+!#j544D!#Sz%4DO!{S$EQ!#h7'!#g_%xO1S4F!#S{%4FO2O3Q2{!#g_$4G!#SU&!u-$!vd/!uw>3!wD$H!uk$S4IQ2WQ!uS0!#S=4!#Sb+O2S4J!#S%E4EO2S4KO!#S%036O2Q4K!#S%24E!#S%@!u]$O4O2S4LO!#S%,!s^$4L!su$!#]]%!#S&9!s+5AQ4B!{YH4@!{K2!{%$M!sJ'!{K7DO2S4NO2S4OO2S4P!{N-Q!{NB!}>&S4R!{G9P!{G+S!xN7t!{0;AO2S4T!{0&U!x[-!x<;O!#<4$2!#3`$!#]$$!#5a%p,2ra!#5c0g01AOS4VQ19f0g01B4S4WQ19g01BYO2S4XO3g01C>S4Y!#lP$1!#69&!#z?&!#}_%raO2S4Z!s9$!#50$V!vw$fQ!sw$!z[-4O1!#3N$[O3Q!s}31!t|%!ty&:!sr/f0Q!sY80!#7L%!s>,!#7S&!s8+!sZ/!#7a&4ZO2g01D`!s@'6Q1CQ4Z!#QQ%hQ4Z!s;$3=!uW'!#7q%\g01FJ!s8&!#7u2!uk$4\Q4XO3S4]!tQ-!#827!yn/!y0/!~<&!x_&S4^!xb>!#4l3!#xA1P!#4l4_!#4l&_!#4l$`g01H4!#a`3Q!#ub14!#v&-!x6&3!#~1$4a!#5$%!ty'!un'!#3zF`O2S4b!#3z14JO2Q4b!#3z3`!#3zAa!#3z'c!#3z/`O1Q4c!#3zZT!#3zHR!#3z1DO2S4d!sJ'!#3z6E!{r%eO2S4f!#3w,g!#3wB!#5\$S4h!#3w8f!#3w'i!ym3!sK&XQ4<!#3_%jO4S4kO4S4lO4S4m!#bL@!#3g&!{D-!#3n$c!#Oj$H`Q1AQ1RQ1?!$2{%4S4nQ1=O3g01JGS4oQ2pp-!#EA%!s2%i2F2mspB112F!w|$!sG,O1S4pg01KBS4q!s?%!sH%O1g01Ki!#J0'g01LGS4rO4S4sO4S4tQ3>!|2%4oQ3_g01LeS4uO1!tN5!tH%!#F{&vQ1cQ3_Q4u!|?%wQ!tH'!sZ5Q4pQ4tO4S4xQ3>g01MdS4y!sd'Q4v!s{'zQ4q!s=-Q4wQ4xO4S4{g01NQS4|Q4zQ!s4$OGS4}!sR0xQ4}!tP=t!sD+Q4sg01P>!s1$rg01PoO3!yk%O3Q3>O4Q1qg01Q`S4~!t0+1qO2O8Q1sQ4~!t401sO2!~5$m!~5H!#@a+!z~-!z@/!s+&!#CZ04nO2S50O2S51!#@l$52Q2WQ!zV$53O4S54O4S55!tRGS56Q4yg01RLQ27Q1:O2S57Q57!tG$`Q2_!$&R$58!s7$_Q1EO1!wi&59Q59Q2pi2G2ro!v{$GS5!#OM$DS5;i2H2rv!s5$HS5<i2I2fc!s5$IS5=i2J2p!s5%JS5>i2K1F!s4$KS5?i2L1R!s4$LS5@Q4qQ57Q5?Q1cg01S8!tb&AO1S5B!sD'>Q1cQ57O1Q4qQ1:Q5=!#9]$O1S5C!zP$`Q5<!{r$`!sK%58Q5;!s\$8O1S5D!s:$9Q5:!s:$9O1S5E!s:&2pQ5E!|V'O4S5FO4S5GO4S5HO4S5IO4S5JO4S5KO4S5LQ4|Q5@Q5LQ4}Q5AQ5?Q5K!s2$!tx$5JQ4}!ts&5I!zM$!tk$5H!sJ$!tf$5G!s2$!t^$5F!s2&2p!~'-SeS5M!t`&!s$03!zC%Q55Q4o!su$AQ5Ai2M1r!vs$MS5NQ!uf&A!s%$BQ5BO4S5!$&w&4gO2!sb$A!se$N!xa'PQ!w7&8Q!si%5OO4S5!#6J%O1S5RQ4y!s]$P!sZ'S!t6'!sc$5QO4S5T!v?$SQ5T!v?'PQ5Q!us'NQ5O!s>'!tk%MQ5A!u]%S5U!uX$5RO4S5VQ4gQ4~Q5A!u%$O8Q1}!s6$8Q1}O2S5WQ4lQ54!u~'!u&&!|z+!u\,!tk&Q5RQ5VQ4i!s|'i!s|$2T!s|&2TO2Q4kQ53!u^'8Q5Ni2N1!{P%NS5Xi2O1l!s4$OS5Y!ut'X!ut,Z!ut$YQ5Z!u\'X!tI$UO4S5[!uS$Q4IQ5!tk+X!tk,!tD&X!v|'\Q!su&!s/$!sd&O4Q2U!u8&2UO2Q4HQ51Q4y!z2$8i2P1a!to$PS5]!|>'8Q5CQ5DO4S5^!sx$]Q5^!zf'8!vW$M!|9$!yx%@!x_$Q32Q50!t$$0Q1!~[%1S5_!s{$0Q!#Ek%0O1Q5CO4S5`!t$$_Q5`!t$$!sH$5CQ5M!st$!t$$1WQ19O1Q1=Q4ng01TT!#GN&!#g{$U?!sw%4n!#na%O7O7Q2VQ2V!ui'VO2O>Q2WQ2W!w~'WO2Q4j!s%$!xG%jO2O=O;O;!$@7$1F!s?$7p,1FO2!#G46Q4~Q!#G`0!$@m&fcQ4~Q2`!s1$O2Q1}Q1}Q5Wp,1mp,1m!t$$9p,1mO2!#E_+!s-&!sB$!#78'2OIO;i2Q5lemm!#mj$Qg01UnQ3NQ3OQ3PQ3QQ3RQ3SQ3VQ3W!#`j+!#l>%Q!#l7%Q3aQ!#ke%!#gB;!#dX?!#e5$uQ3nO3g01W^S5aQ3s!#dh%S5b!#hIZj!tGBnQ3tQ!#h+'S5c!#gZ-!s`B5a!s`,O8O8Q3xQ3y!#e[$!#eO$!#eF$!#e>$!#e6$!#e-$!#dS,!#vh$X!#_n$!#^c$5d!#de%<f1f2O2S5e!#MP%0f2f3O3!#cv'!#c|7f0!#e$%IO2S5fQ1?fIf7fBO5!#c`$!#cU$!#cJ$!#c?$!#c7$!t0&DQ1?O3Q3LQ10f!#`|$@f0O!#g8$1f=Q1?f0O6i2R1H!s_$R!|8$XE!#~32!#MY:!#?%%!#S:/!#>xBgg01YgS5h!~D$:g01ZAS5i!s4%Q!s/~!s/7!#?s$!#f5%!$7>I@Q1:fOO2S5j!$$~Q!s`$MO2S5k!#Jw$5l!#L:1R!$=|+!#L76S!#_y$S5mQ!$AIONO2S5n!$%7<5m!$%73!xI%!sH&!#Xx&PO2S5o!$$m2!#F/E!$Ng9>f=f<p!$Na+50f;f:f9!$ND&p!$NBUf4f3f2f1!$N6%!tk4f0!$&F-Q1;g01Z[S5pQ3^g01\;S5qO1p,1mf0!sF']YS5rQ1q!s<1_9S5sQ1qf0O2g01`YS5t!s5$Q1A!#NS&!ww'uO2i2S2m'!}2$SO2i2T2t6!s4$TO2i2U2t5!s4$UO2i2V2t!#qD$VO2i2W2t!#Y}$WO2i2X2a7!s4$XO2i2Y2a!sl%YO2i2Z2a!sl%ZO2i2[2a!sl%[O2i2\2a!sl%\O2i2]3a2!t[%]O2i2^3a1!s5%^O2i2_2t!#Q9$_O2i2`2t!#3:$`O2i2a2t0!s4$afCQ!}}'!}o~!}ok!{g+!}ePLO2S5v!}e&w!}e2Q!}eAR!xl'x!}eB5l!}M9x!}MC5j!}CmQ!}C~!}CJ5u!#XH%S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^O!{=+!{7%p,2t1!{+~!{+8!z{Wk!z{WKO2S5y!z{&z!z{+5o!zt?Q!zt'{!ztCw!zt9{!ztDn!ztmP!x0$!zw~!zw~!zwWp,2t2!zo~!zo/!zfWv!zfWJO2S5|!zf&}!zf,j!zf?P!zf'~!zfCz!zf9~!zfDk!zfmOp!$hb6!zi~!zi~!ziBQ1v!z_~!zVZy!zVWIO2S60!zV%61!zV,n!zV?O!zV&62!zVC}!zV862!zVDv!zVmN!zV:Q1v!zW~!zW~!zW6Q4O!zOx!zFW|!zFWHO2S63!zF&!$2w+5k!zF?N!zD%5O2S66!zIB61!zI96!zIDy!zImM!zI=Q65!zJ~!zJ~!zJ+!zBr!z9V!#4w%!z9RGO2S67!z9&8!z9,v!z9?M!z9%9O2S6:!z9C!#W986:!z9D|!z9mL!z9?9Q6!z:~!z:~fA!z1f!z$W3!z$WFO2S6!$7I%6<!z$,y!z$?L!z$%=O2S6>!z$C8!z$9>!z$C60!z$mK!z$?=Q6=fI!z$~!z$sf@!yx]!yoW7!yoWEO2S6!$Gz$S6!$?X+5|!yo?K!yo%AO2S6B!yoC<!yo9B!yoD3!yomJ!yo?AQ6AfHfG!yo~!yoif?!ygT!y^W!$NPQ4d!yT&C!yT+60!yT?J!yT%DO2S6E!yTC!$N-86E!yTD7!yTmI!yT?DQ6DfGfFfE!yT~!yT_f>!yLK!yCW?!yCRM!yC&F!yC,3!yC?I!yC%GO2S6H!yCCC!yC9H!yCD;!yCmH!yC?GQ6!yA%DfC!yC~!yCUp,2t3!y>B!y5V!~z&!y5M<!y5&I!y5,7!y5?!$v+$6JO2S6K!y5CF!y59K!y5D?!y5mG!y5?JQ6J!y3%fBp!%GIZ!y8rp,2t4!y09!y#WM!y#R!$K~$S6L!y#,;!y#?G!y#%MO2S6N!y#CI!y#9N!y#C4d!y#mF!y#?MQ6M!x}%fAp!%MJ_!y&hp,2t5!xz0!xqW<!xqH4h!x`,!%-0?F!x`%OO2S6P!x`CL!x`9P!x`DM!x`mE!x`?OQ6O!x^%f@p!%S+d!xc^p,2t6Q5h!xR356!uR>D!uR>4eQ4e!uP%f?p!%UXp!uUMp,1mg01b:S6Q!uH'g!uH>C!uH?OQ4O!uF%f>!uH~!uH$!yv1S6RO3Q1;Q5pQ3^Q!$0e&p,1mO3S6S!sA$!$0e&!s<'T!s<$s!s<&O2S6UQ5t!s5&!$0g,S6VO2S6WO2S6XO!$|\$pQ6RO2Q6QQ6SQ6Xp,2MU!s4$TQ6Wp,2WM!s4$UQ6Vp,2MIp,3BUF!|A'!s$AQ!%^'~!%^'<Q5gOHeO4O2OBi2b3sfEpB212bO!$>%$b!s+$4!$=T$!s2-!s8+0124!yZ$dQ3BQ2eO3Q!%7\9Q3J!sF$!sZ$!%704K!sc&!%6p4M!s]/0Q3HQ!${r-}!s^%!${g2~!s=$g01bUS6YQ40!$Uw'6ZQ6YQ42O!%:V&43!sR$S6[!$Y#%6[!sH$5!sY'g01bn!${E>!tj$3i2c1x!s1$!$C0$0Q6ZpB1123!s+$cQ47!s~$8O1g01cOg01eBS6\!#7k%BO2S6]O1S6^fBfA!#8/%6]O2f?!$:h$g01eb!$Vl$fMS6_Q6^Q6^!$~<&g01flS6`Q1=!s\$S6aQ6a!uz$gIQ6_!vp&6_O1Q1DQ!$Lo&6_Q6_g01gn!s9%Q1Df1!sI$f0O1!t'%6_!%#%$g01hK!v#%!wW&!s+%c!tX$ag01hn!un$_!uw'\Q10f0!v3'!x{$!tp$f0!#4;%cg01iSQ6]Q6]!%>V%6]O2O<S6b!s|%Q6bO<!$K-$g01j@Q1=Q4=O2g01jb!x`$N!s9'!u8&!uz%4=O2S6cQ4=O3O!%+Q&4=!%?]-6cQ1!sD$O2!s['NO2!z?$!$L?2Q!$L96`Q10f1O2!$L@+!$I~E!%39&!$Iz@!wt&10f0f0O!yX%9f0f4O1!$Hj,!$Hd%i2d!%,6%!sC%di2e3z!%,e%ei2f3H!s3&!%1o$CO4!$Nw:g01k<!%@#&Q6Y!y''Q!vH%!%,$%!sG$Cg01k]Q1Qg01l:!sZ'O2Q1R!y6%!|J&lW!sB%Q1gg01m>g01mdO!%@3'QO!}w%Tg01nJg01nf!%AO'6deQ6dQ!$PXYg020N!wW85bO6!%9Yws!%8d/S6eQ!$P60!sz96e!$Q2Do!$PP,!$PRK!vX&5dg021!%4q%!{p&1=!zx$!$P?$;Q3zQ1N!%5R$O!%5B;f0Q1?fJf8fCO!#8P$?Q1;Q5fQ1NfIQ!%zH$ei2g2H!zG%gi2h2H!%4c$!%5D$!#9;$!$Pb5f:O;!s0$!#9cAn0112001!%QF$!$P}$!sJ+0OB!#:W&i2i2A!s2%ii2j2HN!sf$ji2k2Hi!s2$ki2l3x1!$Fl$li2m3x1!$Fk$mi2n3x1!$Fj$ni2o3x1!$Fi$oi2p3x1!#5N$pi2q2x!sL%qi2r1!s~%ro").
Qed.

  (* [comment removed for export] *)
  Lemma memchr_words : forall (k : nat) (i : Z) (x5 x17 : word),
    Z.to_nat (n - i) = k -> (0 <= i)%Z -> (i + 8 <= n)%Z -> ((A + i) mod 8 = 0)%Z -> NOB i ->
    evt usegs POST (ST 0x2ae28 x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) (Z_to_bv 64 CMAGIC) (Z_to_bv 64 HIGHS)
                       (Z_to_bv 64 (c * ONES)) (Z_to_bv 64 7) x17).
  Proof.
    induction k as [k IH] using lt_wf_ind; intros i x5 x17 Hk Hi Hi8 Hal HN; pose proof A_bound as AB.
    pose proof (readable8 i Hi Hi8 Hal HN) as HW.
    pose proof (bytes_at_read usegs m A buf i 8 BUF ltac:(lia) HW) as RD.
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
      pose proof (u8ro_read usegs m A buf i b _ BUF Hn ltac:(lia) eq_refl) as RD1.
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
    evt usegs POST (ST 0x2adf8 x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 x15 x16 x17).
  Proof.
    intros i x5 x13 x14 x15 x16 x17 Hi HN H14 Hal; pose proof A_bound as AB.
    zstep. if_cases K; zify_cond K.
    - (* [comment removed for export] *) apply H14 in K. subst i. zstep. zstep. rewrite <- res_none at 1; [finish| exact HN].
    - assert (Hin : (i < n)%Z). { destruct (Z.eq_dec i n) as [E|]; [|lia]. exfalso. apply K. apply H14. exact E. }
      destruct Hal as [|Hal]; [lia|].
      destruct (readable i ltac:(lia) HN) as [b Hn].
      pose proof (u8ro_read usegs m A buf i b _ BUF Hn ltac:(lia) eq_refl) as RD.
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
    evt usegs POST (ST 0x2add0 x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 (Z_to_bv 64 (A + i + 1)) (Z_to_bv 64 1) x17).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_memchr ()) [] "#-OTp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g01fMS10g021OQ10g0000S11g000NS12g0011S13g001OS14Q!s%1g0024S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<Q!s%'g00A1S1=!t>$1eBS1>g00>1S1?g003nS1@Q1;p,2a2O2S1Af4O2O1S1Bf5O3g002YS1Cg0034S1Dg003PS1Ef5O2g00:JS1Ff5Q1AO!sc$Gg004XS1Hf6O1g01bUS1IQ1=Q!uZ$:fS1Jg0082S1KQ!tE+0O2S1Lf7!sx$9lS1MQ!uN%NO2Q1EO3O1S1Og00d_S1Pg00IES1Qg00Jjp,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fc!th$p,2a1!v9$p,3bufp,1mOGS1Rg00PjS1Sg00LVS1T!tW7f7p,2t1p,2t2!tc,g00=KS1UQ1;Q1KQ1Lf8O2S1VO2Q!s;&J!v9,1O2S1WQ1M!xr':!xj%XO1S1YO2S1ZO2S1[!sa'?Q1Af8O2O2f6f5Q!t4,V!sj$5O1O2!t7,!s8'S1\f4!vKY2t3p,2t4p,2t5p,2t6OOp,1F!t1-!z~0?6S1]!s4$]!s%'4!s/1!s++!{M&^O1S1_!s2%`!s,%aO1!s$%S1b!s,%cO1S1d!s=,eO2S1f!x6$g00N4S1gQ1<O1S1hp,1mg00NVS1iQ1QO1O7O3pB1000!s+5i203x17pB1120i213x14!s3$1i223x13!s3$2i232x5!s2$3i241i!s1$4S1ji251kpB0125Q11Q!}M-!{|$0Q1Bg011NS1kO3Q1GQ!|I%Q!{V$6CS1lQ1CQ1DQ1EQ1LO2S1m!s7'KQ1Lg008OS1ng008oQ12Q13!|J&oO1S1p!zt%O2S1qO1S1r!|q%O!w^'!w%&s!s6$:O1S1tO2S1uO2S1v!t6$!tJ+AO2S1wQ1FQ1AQ1u!y]%!sD+!zD$x!sD$ZQ1Y!~k%y!s,%zO2S1{g0220S1|!um'>!zk&9O2S1}O1S1~Q!uz%!#33$1flS20!t'$}!~e&S21g01gIS22!si$1!sr%O1Q1n!s]%O1!s?$0g01g!s9&Q1nf!s>$nf0O1!t-&0f1f0O3g01hK!s1$2O3i261y!wp$6i271x!s1$7S23Q1~Q11Q!t[$f0O2!s?'4Q1}O1g01hnS!xL&!tc%1!uT$1f0!sP%Q1nQ24g01iSS26Q1}Q1}g00AKS27!sS$}O2O<Q1kQ1EQ!s9&EO2S28O<f4O4Q21g00jgS29Q!x5$2:!w='rO2S2;g01j@S2<!s9$!vs$;O2S2=O2g01jbS2>!wp$F!t-$=O2!v7&!v|%2=O2S2?Q2=O3!xA+2=!tQ$!sO'?!#7+$2O2!s[&!t4%<!xs%1g00kLS2@Q1W!xj$S2A!to'WO2!s1'YO2Q1x!|k/S2Bg00l=Q1sQ!z7$2!tt'1s!s^,tO2!s<'uO2S2D!si1E!sN'sO2S2Fg00leS2Gg00mA!t#%f1O3pB0!~+$82Ha!w\$8S2HQ2FQ2G!sf'uO2!t$+!sF$Ip-0!s%%!xD'1g00meS2Jg00nES2Kg00o1S2Lg00o]S2M!zx%0FS2N!sW$kO2S2OQ!s?&22WS2P!s1%3@!s-&aS2Q!#7,&2RQ!s_$g010oS2SQ2SQ1k!}Z$2TO2S2UO3S2V!sK%!sC+2S2WO3!{4$1mS2X!xe$2YS2YQ2KO1!s?$39S2Z!s5$g013YS2[!sh$[!t;%4US2\!|M$f2g0147S2]Q11f3O2S2^O4f1Q!sF&O4g0153S2_!s5$g015QS2`g0165S2a!s;'6`S2bg017?S2cQ2cg017_S2dg024?S2eQ!sQ&Q2bQ!sG$Q2dg018?S2f!sB:9GS2g!sB;kS2h!uA%<CS2i!|Q,jg01;9S2kg01=mS2l!sL%:VS2m!sL$4!wB+nQ!s9&5O2S2oO3S2p!ue$<fS2qO7Q!tM9Q!tH$Q!su,]!#6U&2!}T$sg01W^S2tQ2pO4Q2qO7O7Q!u]9!t1Bpg01=FS2uQ2j!sq&g018cS2v!s]7f5O6S2w!t>$1gQ2cO1Q2`!tFVsQ2t!tA,!srD!uQ:!tr96O6S2x!tOBoQ2kQ2n!tO&S2y!tT/!s~97O6S2zO8O8O8g01>P!sL,dO2S2{g01?2f0f2Q27g00UhS2|g00f<S2}!#5P$2|g01?df0f2O2Q2}O3dg01@P!yt%f1O3O4S2~i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#9J$=i2>4__x3!s4$>i2?4__p!sP%?i2@4__p!sP%@i2A4__p!sP%A!#4W4Q!#8B-1?!#;&$S30!#7z&f2Q30!#8?,30!|?$f!#83$!sI%3Q1EO3Q1Cf6Q1Ff!sC&f8!#Ab712<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q1PQ1QQ1RQ1SQ!#GX9@!#GX6!#FE,LfAO2S31O2S32Q!#Fv1!sA$3O2S34f?f>!s],31!#F|-S35Q1\f=!#FolS36!#Fr$!#EH$Q!#E;$Q!#E6,!#9[$fA!v{+4!v{$f4!u-$f5f7f;O9i2B7__arith!yC$Bi2C7__sat19!s7$Ci2D!s7%20!s7$Di2E!s7&1!s7$Ei2F3z18!s3$Fi2G3H!s3&Gi2H4cstr!s4$Hi2I3Hk!sl%Ii2J2AB!s2$Ji2K3Hal!yp$Ki2L2HN!s2$Li2M2Hi!s2$Mi2N2H!#FV$!sD%!#@z$!zj%!zb%!zZ%4Q10Q1j!zT$!#Fz5Q2Sf6!#Bu$!#Fy,Q1lQ1{g024cf9f3f2O3g01ZAS37Q1p!s%$=g00TDS38Q1pO1S39g026SS3:Q!#Fs&Q1>f:!#;E$0SbS3;Q1p!{l%<O3i2O1b!to$OO2Q!s}-Q39Q!sk2;!tn$3<O!uH%O!{-G:!{-D;O2S3=O!{'-2=O2f9f8!zv-=!#Nt0\f7p!#Ndq!zp<f0!v/<=!v/+g0271!sB0>O1f1f0O5g028VS3>!s;&Q1qO2g028nQ1Q!t:%L!s\%f?f2g02:P!v7&?O2O1S3?p,3BUFf1Q1|Q!sm%?!sm&Q1F!#H\%?O2!#G'$3@Q!#J3'3>Q1nQ1Fg02;kS3A!sa'24!s,%!#HyCQ26f?f?!#HZ$!t^$<Q1qQ1r!#Hl&!t@$BO<f0O4Q3@Q!#LD4@O2S3CO1S3DQ2SfB!#K@'!#HE&3CO2!ug$nfBO!#4M-3S3EQ!#LO>23Q3DQ24Q3C!uDKQ3CQ3C!u4&3C!uG$!td%!sZ$Kf0!tO,!sa%S3F!ti&!t2&0!t2,2S!t]$nQ3Fg02<MS3GfB!u?'!v@&!sa%2O<O<f;O4Q3EQ29fCO1!#H<&nfCO1O2Q2:Q2;Q!#L&-CO2S3HO2!#:a/!s7$!v^0HO2S3IQ3H!#:d-H!#K}-3I!#K}8D!#K}%!tD%fE!t91fE!t81fEO2S3JfE!t6,fE!t50J!t52fFO2S3K!sh$AQ2BQ2CQ2EQ2HQ2I!#=:%!#Hi%Q!#Hb%Q!#H=$1O2S3LQ!#H&%!#B>R!#Ax?jQ2uQ2o!#Ax&3M!#An:3O6!#B;,3MO8Q2{Q2~!#@l$!#@`$!#@W$!y?$<!s+$?S3N!#?d&!#Ui%!#6h$Of1O!#O/%!uT%P!#>o3?S3Qf0Q1FfKQ1AO2fKfEO3!#;E$!#;%$!#:v&P!#;/%2!s7$Pi2Q3z!#;^%Qi2R3H!s3&R!#;B$!#;;&S5cstr!#;/$S!#;B$!#;;&T2H!s>%T!zv$<Q3?O2O;Q1=Q38Q2Z!#9R%RO1S3Sg02=1S3T!#4n&3?!#N@'4Q3;Q3RQ2JQ1pf2Q2Y!s`&U!y-$3g00;FS3V!#ec$;dS3W!#8Z/@O2S3XO2S3Yg00>NS3ZQ13Q14Q2rO1S3[O1S3\g00?[S3]Q3\Q1Eg00@>S3^!s4%!#3?$_O2S3`O2!#<P%38!#^2$3aQ38Q3RQ3aQ!u6+f0!u511<g02>6S3bQ1oQ1;g02>aS3c!s1%?JS3dQ1og02?hS3ef0O1O4O3S3fO2S3gQ1hi2U2bsn10112700021112U00!t'%!uf'@Q1of4!#Be$hO2S3i!#<E&S3jQ!vA$!#;F,XQ3`!|g$!sB&1Q3X!y|$=Q!uK8!sa%!z:%k!uV/gQ1h!ti7iO3i2V1z!tQ$VQ3VQ3S!x;03Q3UO3S3lO2Q3S!tG2f0!t$BW1o!t$$W!uP%g02@hS3mf3O1!wj'a!v>%!u&%nQ!v-,Q27!sD+!v\03O2!v^%o!#42$!sK+!t#%O2Q3oO3eQ!x8'Q!x3$Q!x-$Q3eQ3l!x&%g02BD!sX$6!v`-3Y!vV,f0O6!wN&1EO2g00AeS3pQ3X!s[$!{%,@!t/$YO2!wv&g00BFS3q!x0+6g00bPS3r!sO%g00EHS3s!z{$;Q3_O3S3tO3S3ug01FJQ3YQ3\!s>$O6!uZ%g02C!#>z'3u!ts'!wO$f!vP$US3vO5S3w!uv&!v9&wQ3oQ3ae!}=$G\S3x!#CD%!#I'?Q3]!}9$9O1S3yQ1M!#hs,!s%2]!sA1!#hr$3z!#h['3{!s1'!s9,|Q3^Q3yQ3|!}p%}g02EXg02FDg00VHS3~!tP'^O1S40!#f0&]!#V_,4!s'$2O1S43Q3^Q!sL%!t=$2O3S44Q3]!s;&1_O1S45!sL&45O2O3Q3_O5S46!sF$6O1S47Q1Sg00RHS48Q1<Q!s+@g00S5!#3g$49!z@%!#E0$2Q49O4S4:!zU'5!s9&!sK,2O2S4;!st'!sd,s7!sd+<!sV-gpO2S4=!tR1!s\-3!t/0Q1[O2!sL43s11!sM&O4S4>!t,-raO2S4?!u_7!se&f=!u93s1O2S4@!t[69!u9+A!sV'f@O2S4B!u6<!v?'S4C!sW&?O2S4D!sQ5t4!sQ+EO4O4O4Q1h!wn=!s_&Q1\!u640!vB62s8!vA-F!tD,!wF$G!u6<!tc,H!t?&34!t,7t!wo'S4I!u2$!sh+!t/$J!u9>p,2s2!sd+K!t5'2!xX90!sP+L!z5/!wz$M!t-<!zy,N!vV'p!#6x/0O2!#GG%OS4Of4O1S4P!u_8!x@,Q!wm%O4!#ul7]Q!#td+O2S4R!#NM8S4SQ27Q38Q12Q3yO1S4TO1S4UQ3;Q4TQ3}O2S4V!#8^$4Ug00TfS4WQ1QQ1fO2Q4VO3dQ27Q2|Q3~O2S4XQ!#]x%0VhS4YQ3}O1Q3~!sM&38g00WhS4Zg00XHS4[Q1!tn$\O1S4]!tD$\g00Y4S4^Q!sD$Q46Q47O4O2S4_!tW&]g00YTS4`!t,%4_O3dg02G0!tg$!uS%!#7v$!#8f$2Q3tO3!#8%+vQ4P!#3p$[kS4aQ4Zg02H]S4b!xk$9!#lr%4cO2Q4^Q4bQ4cg02IFg02IoQ40!w]$4f0!|0=!s+%!#4Y&!#:p+KQ1LfBO2S4d!#T2-!|U'4;Q4<O4Q4=Q4>O4S4eQ!#3G@>!s`+@Q4AO4S4f!s@&AO2S4g!sV'CQ4BQ!~:'S4h!~=4FQ!}?,H!u,1?Q1AfBO2O2S4iO2S4jQ!|v%S4kQ!|l3K!sb04d!uR%LO4S4lQ!|3,NQ4DQ!{',O5!{,$!wv%1f!sd'7O2S4mO3!z|'!sM$mO4!#P]&Q4ag00]3S4nQ4SO2S4of0g02J_Q4oO1O;!#D$%3WQ34Q!#FA,4Z!s/$<O2S4pQ4^!s4%f0!}M05!ui%qO4!sH+Q4iQ4qO4S4r!#E6'4s!#E633!#E6&!sB&1Q33!#E6%!t=-Q3k!ss$Q!ss+VQ27!sH14Q3hO4S4t!{a&pQ4tQ4tO3e!t7&1EO2Q3pQ33!#Ar74!#Ar'Q3q!tg+6g00D4S4ug00D\S4v!t7$tO3S4wg00F3S4x!s9$!#Ab-!tf/4w!tf$!t[$peO3Q!#A4'!xN&!yw/!y;/!xr1!yA%4Of!{m$Q!#5'1!#4d8Q3]Q!#Ap5!s/2!#B333[!#A\'4y!s1,zO!#Az24{!#Az%4{!#@}$|g00P>S4}Q4v!#A0,]!#M[$4~O1S50!#A^+!sy$2O3!sQ,3[O1S51!sI&5!#A|$52Q3_O4S53Q47Q1S!|T1!~U/fQ!}}0jQ!#=95!w%Dq!v}0S54!$/s:]Q1cO1S55!v/+56O2S57!#988!zo$!#8}&4|O2S58!#8}&Q!#8x$4RO2Q58O3dQ!#8m&Q4YQ4|!#8h-!#8K&Q!#8F'!v7$O4O2S59!#8F&Q4`!s^%59O3dg00ZES5:!zX$pQ4aQ4n!vh4!s+5!#7;9CO2S5;!#7;F5<!#7;;4D!#7405=!#74%BO2S5>!x5,!s<$g02LDQ!#4%%O3O2Q!#B\;!#7E<3HO2O2S5?!#7;&5@!#7;A5;!#7;+5A!yD5g02La!te1!}O1!x{;O2i2X1tpB012X!#33,uQ4vQ4i!#<t$!#5H%f0O5!#3<+5!t#?!~P:4!~_4!#M`4!$7s64~!{?'B!~U-5C!~h3!s$3S5D!~x&5D!}y%Eg00^:S5Fg00^fS5G!~R&!#MM-!s~$!~m01]!#N;$5HO1!sN-B!sN,13!ts$S5I!#CY0]Q4!tV$JO1S5K!td'LQ3^Q5IQ5L!td%MO4S5N!#3\%!vw&2|!#@~$_XS5OQ1;Q4qQ1[O3S5P!#Dj6!s+2!s/%a!v5;QO2S5R!sn6!#3K-SO2S5Tn010!s#$20000S5U!#3\E5EO2S5V!#3\157O2Q5V!#3\25E!#3\AN!#3\'W!#3\-!s^$5W!#3\$`ES5X!zx$!#3Y6!~]/5=Q!~4/5?!}x6!}F/!|}7!#?Z/6!~'%Y!}'4f0!}&;!|}$6!xQ%Q5P!#A{%57Q3sQ5I!s2$MO3O3!s?,4mO3!wP-101Q5Ug00c5S5ZQ5PQ56Q5QQ5SQ47!yp$M!#kF%5QO2!s1'SO2O9O4Q5PQ2|!#Iz$f0O2S5[!wT&!z#%5Y!z#$f0O3!tq$!sA-!un/8O2S5\O2S5]!sV,!#ug-!#4~/!s+5!#7{9FO2S5^!#7{E!#7x;5>!#7x/!#7u%E!#N\+CQ!#GS4F!t8%S5_!#7xJ5_!#7e%!#7bB^!#7b'!y`B9O2S5!#E\%!#7e0!y@$f1Q5RQ!}H3!#w\:i2Y2KbpB112Yf1!x4<7!t=$!#3_$aQ2}O3g00g9S5bQ11!#Ei%5]O2S5c!#G5%!$/C$\S5df0!sG&1[O2S5eO2S5f!sj$!#GA$f0Q5\g00gUS5g!s1$2M>!yQ$Q1=g01m>S5hg01mdS5ig02N`S5jO3S5kf0Q5kQ5bQ5hQ5i!s+$hp-0f0g0212S5lQ2GQ5li2Z1cn0112Z0003!v4%i2[1e!tO$[g01nJS5mQ5jf0O6Q5lg02OFQ5l!$B\$212Ti2\3Heq!s3$\!#Kj$g02Oe!#d`$O2dO3O2S5n!#Gx$2|Q5dQ5\Q!ud%o!ud$Q!vK%5e!v@+Q5d!v~&:O2!|r%p!v711ZQ5gQ1Zg02PA!$@}$!#z}+F!#z},3K!#y\$5q!#zv4Q!#zq$F!#zq$F!#zqKFfF!~r%!{]$!#zq&3BO<f7O4Q5q!#zf5GO2S5rO1S5sQ2SfI!#zf35rO!#zf&I!#zf15t!#zfB5sQ24Q5r!#zfK5rQ5!#|t&5r!#zf&IO1Q!#zN$IO!#zN@Q3GfI!tz'!#zI'I!#zI'BO4Q5tQ29fJ!#zI-J!#zI9JO2S5u!#zI1!s7$!vA0uO2S5vQ5u!#zI,5u!#y:-5v!#zI8KO2S5wO!#zL,L!#zL1L!t;1fLO2S5xfL!#zL,L!t80x!#zL2MO2S5yQ!#zL6!#zF4!$CL$!#zA+!#z&YkQ!$BC%YO2S5z!$>X&!s^@5zQ2ug01;`!sl$!sf%sO2S5{Q1;O3S5|!$AV,!#zR8!$:r,!tH$}!xR$Y!$QF%f!#x[$!#ym/!s+$P!s+$Q!s+$!#yT/!s+$!#yK/!#3e$!#3D$~!#3D/`!$RD$60!#3D$!{N&C!sH+!$<R%61!sF&!$<U$f1O3S6!$Jx%S6!s>'1f0O3S64!sd,2f1O2S65!sd$S66!sX%Q66!sX&3f2O3S67!s>%g01@o!t@%f1n20!#9S&120!#6N&]1m!}5$]i2^1n!s1$^S68!u/&6!$W`$]!s+$^S69!#8e%of;O2S6:Q1Z!u1%;!z7&!s9$O3S6<g01cO!#3i+IO2S6=O1S6>fIfH!#:F%6=O2!#:Q/!$P;%!#>u0IO2!#>r-Q1\fEg01ebS6?!#4y%6>Q6>!#4c16=O2S6@Q6@O3!#4RB6>Q6@!#4MI6=Q6=!#3^%6=O2O<S6A!sh&6AO<!#8:+I!$493!uA$rO2S6B!#8A;I!#8A$I!#8AKIfI!#8A%I!#8A2:O4S6CQ6B!#8D/5uO1S6DQ2SfL!#8:,5v!#82%L!#8216!$3rC6DQ24!s~$!#82JuQ5u!#82&u!#82&L!#82'L!#82EL!tz'!#82'L!#82'EO4S6FQ6EQ29fM!#85-MO!|Q$G!#885MO2S6HO2S6I!#8;/6!$3^2!sK%JQ6!$3^-6!$3^/6!$2O+S6K!#8>/NO2S6LO2S6MQ!#8A'OO2S6N!#8D/O!#8D1!sI$OfO!#8D,O!tA0O!tA-P!s[&PO2S6QQ!#8G7!$3j5!$3`-!$N+Bt!$32+!$2]@!yN'1f0f0O!#3Z$<f0f6O1!#72k4Q!{N%!xc0!xT+6IQ6KQ!w6%6NQ6PQ!v2>!v56!$XX%]Q11f!v}$R!$X<-S6S!$76Y3MQ2yO7S6T!$6L'6T!$6LG=!tx&1CQ3OQ1Ff0f1!xh%U!s:$PQ1Ff!t{&VO2S6W!$ND4f0Q1AfUfO!$6I6!wNYfBO;!s0$Y!s6%!s2-Y!u-$Y!#:k&aQ3~!#H-+!#KH+Q5f!s@$!#K-,Q!#Hq-o!s^0!#Hf-p!s^11ZQ!#=3,60!s^%1!#=$06!#WF$Q1IQ62O1!#<p&X!s7$4O!t&'65!sM$S6Y!#<`&Y!sH$7!sY'g01bn!#<Y>!te$6!#5]$S6Z!tV&6X!wP$6!s+$7S6[Q6;!t#$<O1g02QhfIf<!{@j3NQ!$<3&U!$<3$!xhrf;!$2i$HQ1KfI!#98,1!#rW+!#=q+LfJO2S6\O2S6]Q3ZQ3\Q!$:U%!s_%Q!$:U%!#:#-^O2S6_O!#s?&!#s'-!#>l&KO2S6`!#>o-S6a!#r}'6b!#r}26\Q6_O2O2Q6bQ!$=w$!sB/!sn0c!#6j%<Q6cQ6cO3e!tL-@Q1;Q6]O2!sv'3q!t'+6!#eM%6]Q!$4~'6^O3S6dO3S6eQ4x!sB$\!s<$!zs%1<Q6eQ6cQ1<!#r26!#YrB6aO2S6f!#YVP!#YF$G!#ze1!s=&J!#Y]:5wO2S6gO2S6h!#zu+6i!#Y\A6h!#jC&6j!#Y_A6`O2S6k!#YbH>O2!#Y_'S6l!#jI-T!#trV!#eV33!#tV/S6mO!#e\26n!#hk%6n!zw%oQ!#t`-!$6b'1MQ!sd$!#ha+!sA/1`!sA&6^O4S6p!#tJ/!v}/!v^86f!vK+!u{0!vI&!$|b/!uU'bO1S6qO1S6rO1S6s!uI+2S6t!#gDE6oO2S6!#Rz%!#gD+TO2Q6u!#gD26o!#gD@!ug$O4O2S6vO!#gD,!s^$6vO3dQ5:Q!#o<%!#su`L!#K%-S6!{6$xO2S6y!|NWH!|N9K!#c,@LO2S6zO2S6{O2S6|!|X-}!|XC|!|X+~!|X7n!|EG?!|E/70!yH-!xi;!#id%X!#53&kQ6dO3Q6a!#sU$!#8B&6g!#8,3]!s%65KO1S71O1S72!|Y-73O1S74!#8\%74!|^$75O2S76!#8W96zQ!$v,'O2S77!#8M'78!#8M25wQ76!un$78!#8M25w!sn19!#8M'79Q79!#8M6gO2!sv'3q!t'+!#8M'g!#8M+75O3S7:O3S7;Q4x!sB$\!s<$!#8M'7;Q79!#8M8!y%/!xb86y!xb+70O4S7<!x=B!#5\E!#x21!#5q1!s/$73!x%/=O!#5o27>!s95?!#6&%7?!xJ%@!#6&/5!#w=,!sd$!#6&+!$'o-!t:$2O3Q75O4S7A!#6&0}!#}YG77O2!#lg,!vQ-!#622]Q!#5r/7B!#5rE7@O2S7C!#5r16tO2Q7C!#5r27@!#5r@!uW$O4O2S7D!#5r-!s^$7D!#5rnM!#5r/7EO2S7FO2S7G!$&o87H!#5uAI!#5u8LO2S7I!sS'!#5x06H!#4I$EO4S7JO4O4S7K!xBCn!#q{<7G!#5hF@!#5h,O4S7L!x~+!x_;!#5h2{Q7:O3Q77!#5h+g02SUQ6x!#5j24!{r$M!#5>&M!{r%N!tO$!#5;2g02U<S7OQ1JQ7E!#=b6!s%~!s%aX!~^3!s$~!s$&S7PO2!vp%2S7Q!$Y1'!$=b$1JQ6wQ1uO2!#PY%!xs+7Of0!s]&Q!s]+V!#8s/!wI%6wQ!t10RO2!#8^&xO2S7Sg02UZQ6w!$=k$!t10Q7S!t2+RO3eQ4ug02WGS7T!y;$!#8}'NO3S7UO3S7Vg02X3!sD$\!s>$!#9#+VQ7R!#9#8!|=E!~Z16H!#;B+S7WO2S7X!#5t0LO4S7Y!{w@!$=tH!s2+!s%74!#>J'S7Z!xH5[!s95\!#9E&\!|Q%]Q4}Q7T!$1i07O1S7^O1S7_!#9:,[!#9U/1MQ5JO1S7`!sI-Z!#9]&NO4S7a!$>,5!#5VBQ7Q!#5W27IQ!#5+$Q1hQ!vr+!#9k2!#9n$rO1S7b!ug+2S7c!#9sF]O2S7d!#9s17BO2Q7d!#9s3]!#9sAa!#9s'e!#9s/]O1Q7e!#9snN!#9s0f!|o%g!#9p9h!w@=n!#9i6MO2S7i!sL'!#9i1L!#9i,jO!$=]P1KQ6L!|O/kO2S7l!|O+S7m!#:46g!$=]$7n!#:7AA!#:7/O4S7o!}>'c!#:7D7TQ7FQ7UO3Q7Q!#:7/Y\S7pg00akS7qQ!~O$!#9q5[CS7rg02[`S7sQ1EQ7kO2!u]%t!#H8+u!#H8/7rQ7s!$,%&!u@%EO2S7vO2S7w!s?&7XO2S7x!ss'yQ!sk&1Q1E!#7C3rQ7s!$,|'7l!v0$1O2Q!tR+V!sb&7W!sb8!$t,%!t9%z!s]/!#8//!sQ&Q7W!sR'{O2Q7xQ5gQ7Wg00iDS7|!t3$!#rU&M!#rU,5y!#rN$7}!#rN;M!#rN$M!#rNKMf!$7h%fM!#rN2!{l$~Q7}!#rN/6LO1S80Q2SfP!#rN,6M!|s$nfP!#rN181!#rNB80Q24!s~$!#v3JL!{w$!#v3$L!#rN&P!#rN'PO!#rNDP!tz'!#rN'PO!#rN&IO4S82Q81Q29fQ!#rN-Q!w|$83!#rN5QO2S84O2S85!#rN/84O!#rN0!sK%6Q84!#rN,84!#q3-86!#q3+87!#rN/RO2S88O2S89Q!#rN'SO2S8:!#rN/S!tD1!sI%;fS!#rN,S!tA0;!tA-<!s[&TO2S8!sk%!%#=5!%=Z22JQ2KQ2L!%J[$!%Ii+2TO1S8>O2S8?!sB'UQ2OO3S8@O3Q2XO2!#p3&O3S8A!#p8'!#oq[!%#Q94O6S8B!s[<w!s@<!s=:!%D4G!$,;/zO7O7O7S8C!%EkZ!%&SE!%EM'8D!sVBnQ2k!%'',8EO7S8F!ti,!tR[g02\=S8G!s7$l!v&'nO3S8H!$0W%!#X[+3S8I!$1FG8I!vn2O8!#u5H!s+$?!s+$@!s+$Ai2_4__p4!s4$_!{361Cf2Q1Cf3!|;$Cf4Q1Ff0!$1m&5!#;z$S8J!}v&1Ef!s6$K!%EN$1O2S8LO2S8M!sG+Q1KQ1?!%Ek$S8N!#=g,8O!#8-$8O!t-&!%F$?!%Ez/!s+$_f0Q1yQ1wQ1vQ1mfYQ1AfPfSO8!#qFj!ue$6Q7wQ5gQ1EQ7|!s+$~Q7}Q!#6$/!#5q'85Q87Q!#4S$8:Q8<Q!#3O9!$8@{!%Q&,!$8mF!$7rJ!x9%EO2Q2D!$7go!w%%!#N:%yQ7{O3eQ7pQ7vQ7XO2g02\`!s3'O6!#OA$^GS8PQ!#B=$3S8Qg02_3!s6&!st,8QQ7{!#rX>!#Fj>!#D^,!#Uz%f!#QW/8R!#KG3iQ!#Fb$S8SQ1hQ!#D~A!#O><]!#O53!s>14yO1S8T!#Nt38U!s95V!#O/%8V!#3x$Wg02`\Q8P!$Z75!sf$!#Ny,E!sA-T!sA&52O4S8X!#Nq/!ue%!vq&!#Hb,!#HQ77tO!$eN/8Y!#aS9!#N^+S8ZO2S8[!#NaE8WO2S8\!#Na2cO2Q8\!#Na28W!#Na@!u]$O4O2S8]!#Na-!s^$8]!#NanO!#Na/8^!yy%_!#pGU!zr08^!zr1`!#al8N!#pc@OO2S8a!#O0'!w}%b!#O0P8a!#8G-c!ss%!#O,$8d!#O,58_!#O,$8e!yZ1n!$Ti2!y,;!#Nk-!#32%lO3Q7t!$e=0!z=&!sl9Q!$e=M!#`-,7^!}>3!s$3S8f!}N'f!}N%gQ5FQ!$d]'!#YG'7_!}G8E!s<'5I!#lJ%!s/$!sq%hO4S8i!}X&!uV&!$^I%OQ1;Q8RQ7vO3S8j!}+4!uD'6qO1S8k!u#/lO2S8m!sX74Q8kO1S8n!sS,oO2S8p!$ca18q!}wGgO2S8r!}w28[O2Q8r!}w4g!}wBi!}w+s!}w0gO1Q8s!}w$!$c\6!{C/!z\/!zK3!|~/!#RB&!{B$1!#VX/!$c5P!wj+q!$c#'8[!$c@+8h!$c@,8[!$c@68qQ5ZQ8jQ8ZQ8lQ8o!$c;%8h!#O\%!x;%t!s4'o!$c>%8jQ2|Q!$c418`!yD$!$c4<!#3p$!#4x'Q!#4x-!#4+-!sm,!$cKdR!#6,0u!#54$v!#6,cu!#6,0w!#6,8Q!#6,:88!#5{/!#5xQ8!#5x-x!#5x,!#5u6v!#q2@!zM,x!zM:Q!$cz&8mQ!}a3!$cz<`3KalpB112`!$c{7!x{2P!x{@S8y!$T0$28!#T<%1EQ7wO3S8zdS8{Q8z!#\m&w!sD$!$T0%!#^A/!t@2S!t@4S8|!tC$S8}!xD%~f0O2S90!$ag-1!#]`$6!t23!xq$1EO2S91!$bj-8~!t_/f!#79$S92!$bc08}Q5gQ8}g02aHQ!tV$!#]x+S!#]x,8;!#]x$93!#]x;SO1Q24!s,%!#]xGSfS!#]x%S!#]x2DO4Q93!$bc5TO2S94O1S95Q2SfV!$bc394O!$bc&V!#^/196!#^/B95Q24Q94!u9KQ94Q94!#4T%94!#^/&V!#^/'VO1O!#^/BV!tz'!#^/'V!#^/'OO4Q96Q29fW!#^+-WO!$bc8WO2S97!$bc1!s7$!vA07O2S98Q97!#]~,97!#\c-98Q!$bc7XO2S99O2S9:!sv$<Q1EfY!$bf1Y!t>1fYO2S9;fY!#]x,Y!t;0;!t;2fZO!$cm$!#QI4@!|W,^!#6a/9<!}t%!vB%9<!s1+!|p$9=!v['!}@-`O2S9>!sj/?!sT$!#U=0!#Re~iQ11!~Y%9@!#RpG9@!#RpS7M!}x%7M!$caCi2a!%^V%!$If$a!#S1S3O2S9A!#4T-8}!#4$%B!#4L$68Q69f0!#5l2U!#7-8S9CQ!%{f$S9D!yE'C!yE$S9E!#4Y+V!$_&3VO!$_&%9F!#4`;!}'$4!s,%!#4`GVf!#mN$1fV!#4`2GO4Q9F!#4`/97O1S9GQ2SfY!#4V,98!#4N%Y!#4N2H!#4NCGQ24!s~$!#4NJ7Q97!#4N&7!#4N&Y!#4N'Y!#4NEY!tz'!#4N'Y!#4N'RO4Q9HQ29fZ!#4N-Z!#4N9ZO2S9I!#4N2I!#4N2IO2S9JQ9I!#4N-I!#39/J!#4N8[O2S9KO2S9LQ!#4N'\!#4N1\!#4N1\O2S9Mf\!#4N,\!t;0M!#4N2]O2S9!#jd$!#4Q?aO2S!&@p%!#3h%P!#4T/PO2Q!#4I7cO2S9Q!s_/R!#4w%S!#4L11!$\x7!#kf-!#f7?!#g/$o!s/'n!$p[&!tG,TO3S9UO3S9VQ2t!sO&!s^+2nO3S9WQ9TO3!$`tG!#fv$S9!%eR$!$a$%!%s>%Kf!tH0YO2S9Z!v3%!$]O$S9[!|@/!#eX-S9\f0fcQ1L!$}n%!#a0:!#5'S!tq+Q1LQ1Kf!&L,1!wy'VO2S9]!u6/^!#Bk'!sb+W!sF/_!#;+$!#K3U3kO2S9`!$%V89a!#JoLf0!#Fr-!#Jk1S9b!#Jn%WO2S9c!#Jq8!#>M$d!$%{&9e!#JwT99!#Jw,9f!#Jw,S9g!#Jz59`!#Yq$9h!#J}D!su$!#J}+S9i!#Z9-m!#Jg:!#GH$!#9W+W!#9W3W!#9W'j!#9W;W!#9W$W!#9WKWfW!#9W%W!#9W2HO4Q9j!#9W09O1S9kQ2SfZ!#9W-:!#9W%Z!#9W2l!#9WCkQ24!s~$!#9WJ9!x+$!#9W$9!#9W&Z!#9W'Z!#9WEZ!tz'!#9W'Z!#9W'SO4Q9lQ29f[!#9W-[!#9W39K!#9M2K!#7g+LQ9K!#9B-K!#8,/L!#9B8\O2S9mO2S9nQ!#9B']!#9B1]!sm,Nf]!#98,]!t10N!#982^O2S9oQ!#98CbO2S9p!#3<-q!#98/q!#98:dO!#Pu39r!#92o!#y5'!#8l$sQ2tQ!#x~,!#8SFtQ!#8S/?f0Q9Y!#6S%?!#8A&u!#z0-!#8A0vf0fdQ1A!#8Az?Q1AQ!#7N$KQ97!#4T-w!#8'+!sL$1KfX!wm/xO2S9yQ!#8-X!#\;+LQ1KfY!t#/zO2S9{O2O2S9|!#\>b9{!#8N=!#8K%X!#kB@YO2S9}O2S9~!#\HL9`!#8/&:0!#8/6|!#\':7z!#7o&:1!#7oMg02c0S:2Q9xfWQ9d!#8t3yO2S:3!w$$:4!wF0!x8$:5O2Q1\!vZ0:5!#[v/!#8y'X!#8y3X!#8y&:6!#8y;X!#8y$X!#8yKXfX!#8y%X!#8y2IO4S:7Q:6!#8|0}O1S:8Q2Sf[!#Y,4}!},&n!#6g$!#9+,:9!#9+B:8Q24!t-$!#9+J}Q9}!#9+&}!#9+&[!#9+'[!#9+E[!tz'!#9+'[!#9+'TO4S::Q:9Q29f\!#9/-\!xQ%;!#920mO2S:<!#950m!#7d+nQ9m!#95-m!#8&/n!#8&'S:=!#98/]O2S:>O2S:?Q!#98'^O2S:@!#9;/^!ss,of^!#9;,^!t70o!t7-A!yq&_O2S:BQ!#9>:!#JU&:!#Ud&9R!#9#:e!#9#4:D!#9#0S:EQ!#9&D!$5L8!%$J,!#Y#\!#K='9TO3S:F!$55&:G!sdA:F!$6=/O7!$3dHS:H!uf&!%%e$!va&Y!#<m$9Yf2O!#[s-!#:7+:I!%%k$ef_!$|%A!#:9Sf>g02dbS:J!#:C&@Q1;Q:4O!&hg$Q!#Yp$:3!%#q$:KO2g02e;S:Lp-0Q:Jg02f5S:M!se0!#5e1!#;?%zO2S:NO2S:O!#Gi%!t0/O!t0&Pf0!z`'zQ1AO3S:QQ:Qg01Q`S:R!tD$QO2S:SO9i2b5lemm!&d#$bg02ffS:TQ:3O1Q:JQ:K!vx$y!{^$O2Q!u''Q:MQ:PQ1DQ:N!sB$f0Q!t4$Q:SO9!ss+h_S:U!#7v&Q!#5Y$!~f0!~W+:<Q:=Q!}N%:@Q:AQ!|T;:CQ:E!&Wv0!$AE1P!s+$RQ2WO3S:VQ2O!$A2%S:W!sS&:W!$A>+O3!%2O1!%2E$^O4!&BM}!&aI$!&1e%2S:X!#C-'w!&_,D!$>w+g02i?!tSU9s!$7\M9U!%8C/O7S:Y!$>NO>!s+$?!wz01CQ8Kf3O2Q8MQ:J!~%$?f2Q1Kf3!#B<,:Z!{K%!#6r&:Zf2O3O2S:[!$=Q?!&\S%f0Q1zQ1LfeQ1Af\f_O6!~\qO2!~,$ic!}$'x!}$$!~&'JQ:5Q!'$9'g02j=S:\Q11!#eE2!z[$!#WS-:!$0V$S:_!#eN$:`!st$_!st$S:ag02jYS:b!s9$M!y`+1S:c!|vj!#k,C!#jnJ:cO2!#KLA!#7p%:c!#j+>S:d!weT3O4!yP'aQ:`!#JB+J!wE0Y!#<Z5e!w1&f!sV$=Q11!#w[$3S:g!xN,!#J2'!#^G-2S:h!sd&i!sY$!#{F$!#Wj&!t^%f!y&&1k<S:j!so,Z!#]e0!yS$!'/M%Q1!#Qn$S:kO1S:l!sq'hQ1Kg01k]S:mQ1Ng01l:S:nQ!tT&O2Q:i!#Nk%!%:S$lWS:o!sE'!#B?%!t~%p!#<F+!uT/!%5h0:q!sT&r!sd%:r!t6&!t/'2lBS:sQ!sN&!t/$!#8u$S:t!#BE&N!t/0]!t/1u!t/&v!#=q$:v!#9w%!t/,iS:wQ!sN&Q:k!v%'n!sy,!%hA/S:x!}?,!sl+mOS:yQ!sA'!sl+!tg/_!sl1z!sQ&z!sl'Q:nQ!s<'!sa2!%:,0:{!sK+:jQ1JQ!#hJ'!sw$l!tJ,!#VQ%S:|Q1KQ!xA$!t4$|!x<'1J!s3,!tV,o!s;'Q!x429S!vl&}!wu&}!wu0Q:s!sI'Q!we29!xG%S:~!wN&~!wN0Q:w!sI'!wI0:D!w23Q:y!s<+!w,0!};-f!};5;0!sY%;0!w5/!s<'!si5g!si4!w:0!sM'h!sM6!|q'7P!|q%;1O1S;!#9n&!sa+i!sa/S;3!wh&7P!tg$3!ss$!wh%!s3+!wh/!s;&!}%&!uZ%4!}%4!t8$j!t81!#R;$S;6!sd%;6!t+&!x2,!sI&Q1F!u;&2S;7!x=&7P!t&0k!t&18!t&&9!xT%;9!xT4!sI&Q;1!|w1!st$lO2S;:!sw/;!tX&!xn0!s<'!sj+!t`/m!t`1!#~{$S;=Q;<!xi0!$#<&!sd1nO2S;>!yT4?!xg'!',R%;@!#6I,Y!xV&AO!t^+W!x<&1Y!uV$!s\'BO2Q1Z!x7,S;CQ:o!sF,DQ5}Q1y!sC'EQ:s!sC,F!xZ$!$&>&C!s4'Z!w1%1Z!w10S;GQ:w!sc,HQ;A!tk&;B!vm-S;IQ:y!sN,J!sN,1ZQ1W!sN,K!s_$!s=%!{k+LfvO2S;L!#4%2!sA$wO2S;MQ!#4$-;M!#4$,!s3+!{>0M!#4$7!sx%xO2S;N!#3P$;!$Yx%;O!#423!sI&Q!#8q6fyO2S;P!sj&Q!zf&Q!zf5P!#4<4!sg%zO2S;R!#4F6!s<'!#8M3f{O2S;!#5p%;S!zF0S!#41/!sT$|O!#3t+!#\k'}!#\k3}O!#\k%;T!#\k;}O1Q24f!#Z_Kf}f!#Z]%f}!#\k2nO4Q;T!$6y5~O2S;UO1S;VQ2Sp+01A!#\u3;UO!#\u%!sF&!#:q,3S;W!#\xB;VQ24Q;U!u?KQ;UQ;U!#\1%;U!#\x%!tJ'3F!tW,O!#\~A!sM$!u--!#]+&!se'!#]/$yO4Q;WQ29p+01B!#]/,!s6&!$%l6!sA%2S;X!#oH1!s7$!v\0XO2S;YQ;X!#]D,;!&^o$!~5'!#45$O!#oS1p+01C!}$%!#]>%p+01D!t?1!s9'!tA-!s9&S;Z!s0%!tE+!s5$!tG0Z!tG2p+0!sE%1!$n<4!wz'!s%:2JQ2Kg02n5S;[!#T43!$n\'!s%-8>O1S;\O1S;]O1S;^O1S;_O1S;`O2S;aO3!sm9;_O2S;b!sE,!s<%]O2S;c!s:1\O2S;d!sg,8?O3!s$'Q!tu,!tl';`O1S;eO2S;f!sB&;a!tS3;cO3S;g!sF'dQ!';d$!#VB$!#V~'W!#Vp,;h!w$%!#Vk&!%b:2!s+/!';m%4!%bP%9O2O4f2!%bd/7O2f:!%ba+!'<,$!sj/!sL$6O2f5!s2&:!sl$3!sF08!sl3O4S;i!#X<C`!#X<X!%x_'NO2S;!#Vr&S;k!#b_e!#Y>%6O2S;l!#Ps'!$tB8<O6O7O8S;m!$rpC!s=8g020NS;n!tzV!$>V$PO2S;o!';7/O6!tZ,!$26D!#eE%!uj%^O2S;pQ2nO3Q9TO3!$2''g02naS;qQ11Q;o!sU&4~O2O3!s3&5HO2S;r!$2@'O8S;s!v3YQ!v-W;j!u{2S;t!u~I;r!$4b+!uX&j!uK&3[!uX-1]Q16!#Dy$u!u]0v!u][!zlD3M!xsBoQ2kQ!{f+O7O8!tZ[t!yKO;pQ9U!y5-!vV31!$a#$2o!vF0w!tjD!wm@u!xO0S;x!suC!y]Xl!y]4y!$~'Z!#398=O6!xCBnQ2kQ!#f<'O7S;z!wcI2!~g1S;{!'E#$!s$,!#e6Li2c4__x!$|R$ci2d4__x5!s4$di2e4__x!%nB$ei2f4__x7!s4$fi2g4__x8!s4$gi2h4__x!#l+$hi2i5__x1!#C$$!'=1$!$}o&!#>RF!#J$,f4O2S;|f;!#LU+}Q;1Q5l!#Gw%!#KE+Kf6f3O!#TL-!#Sf&f;O2f9!#NC-~Q:k!sj+S<!sm&f:!#L%'f;O2S<1f8!#Kr-!te$;|Q1Ff4!#KI0<!tW,f9!tY$!#Z^-Q1KQ<1f5!tP-<2!tA,EO3S<!&18&9!s6$!tj-4Q1CfBQ1Ff8!u:$!s_'8!#KQ,!s+P!#id6c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$!'as$!%$g%f0!wf%p+01IO2Q1Ff;!#=<$<5fJfQfIfXfPQ1Lf;!#Ei%IfWf@fOfVf\f]f^p+0!#F%&!#f$$Bi2j!$Q$%7!s7$ji2k!s7&!%%Y$ki2l3z2!#kM$li2m3H!s3&mi2n3z25!s3$ni2o3H!s3&o!#f]9oi2p2r!#wv$pi2q2q!s2%qi2r3H24!s3$ri2s3H!$R_%si2t3H!'2D%ti2u3H!'FZ%ui2v3H!'Fx%vi2w2r!sL%wi2x2q!s2%x!s+$!#hH$Gi2y3H1!u]%yi2z3H1!u?%zi2{3H1!u2%{i2|2r!t2%|i2}2q!s2%}i2~3H1!tr%~i303H1!tr$30i313H1!t@$31i323H1!sZ$32i333H1!tr$33i342!'4%$34i352q!s2%5i362H9!s2$6i372H!w?$37i382H!t}$38i392H!t|$39i3:2H!t{$3:i3;1r!s1$;i3<1q!s1$<i3=2H!tx$3=i3>2H!tw%>i3?2H!tv%?i3@2H!tu%@pB!%~B$012`Q7OQ:eQ7MO2f0!#q4%Tf2O1O3O;Q9f!s;,!#Zl+WO2S<!}3-S<7!sM,!s+$`!s24`!tC0!#{X$8y!%}|$!$fV:90!%~y-!$eg191!&#X-!$eT-92!&#X08}Q!$Xq,9B!s^%6ZQ6[Q9DQ1IQ9EO!%{S39^O2S<8Q!%zv;<6!&@Q$<9O2S<:!t?&OS<;!%iC29^!%yr&<;g02oDQ!$K~+!vd+!#tB'K!sD$!t$$<!sd&!#U&,!uf&<9!uf&!&oH$!t9+:!sa%O2S<=O!%G`0<:!#5,%<Q<:Q<:!&oE%<7!t,,!x[/!$78'@Q1;Q<8!%|//!uH'!%j`&<8Q6dO3S<>Q4xQ<8!%{y3<!'T@&<<!vm$!%|%V!sg&7O2S<?O2S<@!$<|b<7!#c4$!$<|>V!$<|:9!tW$A!$<r'S<B!$NFO9w!tA%!$r/:<@!$r/I!so$!#;J$!%Q0'<C!$=?&p!%[HY]!%$U5!s8%5HO1O1S<DO!%$R2<E!s95F!%$e%<FO2O3S<G!%m]/!%Zc-!sd$!%$j+!sA0D!sA&6^O4S<H!&r,6!yO=!{`$!yA;!w|'<CO4S<I!%3A9!%$Y,<JO2S<K!%$HE<GO2S<!&OL%!%$H+pO2Q<L!%$H2<G!%$H@!uk$O4O2S<M!sx&]Q4`!s^%<M!%3AZn!|R]:`!|B59cQ9eO4S<N!{r/!$VS7!sq0!&_X0!$V2$S<O!{'&!w4;O!%lF0<?!%{0$<:!%1H0!xD&!sl9!%1HB]!{w:!%<23!s_04Q7!{n2P!s3/QO1!s$AS<R!|F'R!|F%SQ5Fg02og!%vd5!sv$!%dP/18O!%wG,!tK$!%2>+1M!uY6!%}t-!tP%T!%2d%<T!tP%UO4S<V!}1&!vr&!&oZ%30YS<W!$~6%<AQ1\O3O1S<XQ1fQ8m!%1m1<Y!|KGSO2S<Z!|K2<KO2Q<Z!|K4S!|KBV!|K+[!|K0SO1Q<[!%1m;!#3aD=!#3a>!{k&!{-'!%1fI<X!%1B%<K!%1[+<U!%1[,<K!%1[6<YQ5ZQ<XQ<JQ1eQ8l!%1[%<!#kv&1eO2Q8tO9O4Q<XQ!%1P-!x'+9d!x'&!%1U0!sF+!#:Z%IO2!sN/!%16d[O2S<\!#@K%O2!#=pb1KQ<!$/:,S<]!#>$DZ!#>$;KO2S<^O!%1>Z9K!$Wo,<_!#>5@!#@z/]!#5m/!sJ&!#>E9!t#$!#>E0!%1N1!}B6!%1N;3A2K1pB113A!%1M'!y;,~!~@+`!%0~%!yw%!#Ul+=!s6-!$Fr&\O2S<aO3S<bdS<cQ<!&C<$1Q<a!#I4+<W!%1F29m!#FO$d!%g?$S<e!%0v1!t4%!#J:,!sj/<!%$E/O1S<f!%1,-<d!tI2f0!sT1g!%1709mQ5gQ9mQ7|Q9m!#y>+\!#y>,9M!#y7$<h!#y7;\O1Q24!s,%!#y7G\f\!#y7%\!#y72MO4Q<h!#y7/:>O1S<iQ2Sf_!#Jz,:?!||$nf_!#xw1<j!#xwB<iQ24!s~$!#xwI:>Q:>!y-&:>!$Vq&_!$Vq'_O1O!$VqB_!tz'!$Vq'_O!#xh&XO4Q<jQ29f`!$Vn-`O!${P8`O2S<k!#x_1!s7$1!#x_,<kO2S<lQ<k!#x_,<k!#w>-<l!#x_7faO2S<mO2S<!$i4,b!$i41b!t>1fbO2S<ofb!$W%,b!t;0o!t;2fcO2S<p!sh$!%goE!%g$O!%dxD!%cWfQ8H!$K\G8H!%c%k!s+$!%by68JQ!%b5-8N!}v%8N!%athhQ1Af_fb!%atpS<q!#5?19m!#4a0r!&~T%317S<s!sQ0:!%6=-<tO1S<u!&nr'!%@5%!{5$!%7S0<v!#YI%1!#g5%2|Q<t!$W6$<w!t0,<vO1S<x!#61%1000g031RQ<tO1f0O4Q<w!#Yo$f0!t6&_O2S<y!#7j'1O3S<z!$7l+!sA,O3S<{O!$10,`!$103`O!$10%<|!#6w;`!#6w$`!#6wK`f`!#6w%`!#6w2QO4S<}Q<|!#6z/<mO1S<~Q2Sfc!#6z,<!$4W$nfc!#6z1=0!#6zC~Q24!s~$!#6zI<mQ<m!#63%<m!#6z&c!#6z'c!#6zEc!tz'!#6z'c!#6z'\O4S=1Q=0Q29fd!#6}-d!yE$=!#7$6dO2S=3O2S=4!#7'/=3!#7'1!sK%5Q=3!#7',=3!#5n-=5!#5n'S=6!#7-/eO2S=7O2S=8Q!#7-'fO2S=9!#71/f!#711!sI$:ff!#71,f!tA0:!tA-;!s[&gO2S=<Q1!&hAL!%2GP9V!#~y0Q9WQ5{!%1pO!tV&1!#b;'!$Q6,!s6$[!#HC$3!#57-f0fl!+PA$==!#4jj!tQ,:{!tQ2>!tQ&!%14,K!$Mz%a!#44,=>O2S=?!sc/!$x<<!%0dL:|!#J5?aO2S=@!#J88!z1%bO2S=AO2S=B!#JB%S=C!#JET=A!#JE,=D!#JE,S=E!#JHA9q!#JHM!t&$!#JH+S=F!#JK,!+24<!#G&$!#7#+a!#7#3a!#7#&=G!#7#;a!#7#$a!#7#Kafa!#7#%a!#7#2RO4S=HQ=G!#7#/=AO1S=IQ2Sfd!$A#3=AO!$vv&d!#7/2J!#7/B=IQ24!t-$!#7/I=A!xD$7Q11!tH$!#7/$d!#7/'d!#7/Ed!tz'!#7/'d!#7/']O4S=KQ=JQ29fe!#7/-e!y\%L!#7//!#5n$M!#6}0!%P|+=8Q=!%Pq-=!%Pq/=!%Pq+S=N!#6r/fO2S=OO2S=!$<7$<!#5r'Q!#6r/g!ss,<fg!#6h,g!t70<!t7-R!yq&hO2S=SQ!#6h79XQ9\f0fm!%?3D!#4^T=?Q9P!%>W4b!#4F-TO2S=UQ11!#XWdQ1Kfc!t&/VO2S=!%?m,O!#XlD!%>E'bO2S=X!#4i>cO2S=YO2S=Z!#4i'[!#4iUY!#4i-\O!#X06!%>;F!sa$!#Wj7!#4ELb!#4E,<o!#4>%]!#4>;b!#4>$b!#4>Kbf!&sW$1fb!#4>2SO4S=^Q=]!#4>0YO1S=_Q2S!}L$!#4>1!%6=&!}i$!#4>0`!#4>C_Q24!t-$!#4>JY!wq$!#4>$Y!#4>&e!#4>'e!#4>Ee!tz'!#4>'!#3r%aO<O<f^O4S=bQ=`Q29ff!#4A-f!sM%c!#4A0OO2S=d!#4A0!'/I+=PQ=!'/@,Q=!'/A/=P!#30,e!#4A/gO2S=fO2S=gQ!#4A'hO2S=h!#4A/h!ss,Sfh!#4A,h!t70S!t7-i!#4A%iO2S=jQ!#4A8tQ9vf0fn!%;3D!%;,Z!#3|$kQ=D!%:x1!#39$lQ!#4=j!'u[/S=m!#4:O!s+0!#f$6=m!#epDc!#ep:=!#Xi$!#em4!%:D7!s`0m!#Ag/!%:;/!#3rBfdQ=VfbQ=Z!#4n3lO2S=n!{O%o!u^1W!u^/S=pQ!'@5'1>Q=lO1S=qfe!~}3!sw$r!|t'!'@@C=qQ=r!~kKlQ=l!~k'lO2O<!~:,=a!'@@-c!#6Q-p!#6Q%s!#6Q;c!#6Q$c!#6QKcfc!#6Q%c!#6Q2TO4S=tQ=s!#6Q03O1S=uQ2Sff!#6Q,=5!#6I%f!#6I2v!vWDuQ24!s~$!v\K3Q=!#in&!zE$<!t\&!#6I%f!#6IEf!tz'!#6I'f!#Ca'_O4S=wQ=vQ29fg!#6F-g!yu%x!#Sj4Q1Kfg!#>{-yO2S=z!#c|1!s7$!y{0zO2S={Q=z!#6h-z!#5W/{!#c|7Q1Kfh!t?/|!sH$!#6o&!#72%iO2S=}!tT3}!tT3}O2S=~Q=}!tT/}!tT0~!tT8fj!tD0f!#fe1f!#fd1fkO2S>0f!#fb,f!#fa/>0!t52flO!%oF8!&F,6!s%'!%3|1!$\D-8@!$\@$XO2!sM4c!$]&3d!$^L+!%4Z$O3O3S>1!sf8!$^[%^O2S>2Q>1!t5;d!s/&8?!sy&!&Oc1!$^3&!$]d6]Q11f4O2f2!$\R+!$]>75!$]>$!sJ+3!$]&-!$\}Ce!$OGOz!$QhGl!s2$lQ:XO3S>!$Ro'!+pcX>3!%5|1!$Ps88O6!+pVG!ufQ!t:99!$R/Co!u~0!#\D$:X!%g6$3S>4!v1b4!v11;{!uqG8D!$W4e9U!tC'!$Uyo:!vpC:XQ2kQ!$b|'!tN/!wOF!%Fa'!$UmU!s+$c!s+$d!s+$!#o\H!#4P+>Q1Cf5!#5L$f4Q1?f3f2O2S>5!#7%,>5Q1EO2!'uL$!sZ&!&0+%f1Q1?f4Q:ZO2S>6!s[/6!#6O,f1!#6N+!$V/$!#fq'f7Q1Kf4!#=C-Q1Cf<Q1Ff6!'ni&!sO$5f6!$SPE!$S>B!#qk9!tc$!#@o%!#:z-q!#Fj1!tY%!&aJ$!sR/fqO2O2f6!s1$Q1nfsO1f8f7f9f;f<fkO>!#Iy,!%?7/i3B3z!$QM$3!sE%vpB!'RCS!#AX$!#>m/!#>^1=fO2S>7!#<q0!#iz+=gQ=!#iq,Q=!#ir0g!#Lm+>8!#<i/h!s;%!&d1,iO2S>!&d10i!sp,jfi!#<e,i!t40j!t4-!#k$&jO2S>!#k$-@Q;:!$|u%DQ1EQ;:!s1+1NO2S>!%S2,;>!$[H/!#tm%!%f9:oO!#uI->>!%,`%!ss$>>!%T5:q!s\1!&,h$S>@O2S>A!tF0!%3h-p!s\1B!%/`%!#?h'?Q!%3>-!s|&O2Q>@O!%&v/!s@$Q27!'v5$O2S>CQ;4e!|T$Q>AQ1FQ>@!sc'5mg01nfS>D!tW,r!tW1!%3z%>FeQ>F!%+}+sO2S>G!%%}%!%+}0tO2S>HQ!%+}->H!w=&Q1J!s3'S>I!u02HQ1NQ>CQ:p!t}&!w0&!$]@$Q>I!sk'5mQ!u$&LfuO2S>J!sx&KeQ>KQ;@Q!%0~,Q>CQ5}!sx$y!s`'!%/l%>LeQ>L!#5R&!%X_S!$rwWpQ2tQ9T!$g'&>M!$ro-!t69!%YoD!%Y4Fk!%Y40!'\'P!s/$3!$4w+3S>N!$fL+6W!wt,1Kf!yV0!%1t%>O!+bH$!#7D:!%Yd$zfJftO!$^a$B!sz0y!sz/!%:R%>P!,OP%epB213!$^$%!s+$!$^L$!uG$3=!s+$>!s+$?p!$]F/!%O98i3!,%^%!$b/$3C!s=$!%[$NIQ!%Nr'9!'1m$S>QQ:}Q:bQ9SQ:c!#7F?>7Q>8Q!#6@$>:Q>;Q!#5F$!%L<`}Q>Q!#[^':!$]t$IQ:gO1!%;%,!%Eb,f!#['/>!%5I$S>!#^6%1!w}$!%Kg'!sg'!%Cu$3O!%9/+Q1Kfe!sq/!#3:1>R!#300R!~C'>S!~}2!%6s&!%K76=yO2S>T!tr&U!y6&U!$l]0:sQ!sI&!%9$7Q=|O2S>V!sk&!,D[%>WQ1!%9%1!sI&!%Jb8i!vU1X!sQ%1!%96/!s<'!%J]7j!sg1Y!sQ%>Y!sg,nQ!s<'!sa2k!w-5!%=Y%J!%B&'!wD1;=!wD0;=!wD'1J!s3,!wL/!s;&!wL3;?!vT&Z!wA&Z!wA4!sI&!wA4JQ!#<G%S>[!sk&\!wA&\!wA5[!wA6JQ!#;u%S>]!w58]!w55>@!vv&@!vv0@!vv0JQ!#;E%!vj0KQ>G!w/,!#=>11KQ>H!#4Z-^Q!#=N/^!#<i&1J!s3,!{M0!&d=%!%I[4>J!s~/_!uh&`!w7&`!sr&!{R-!sI%Q!%II4;L!sp/a!sp&b!w<&b!w<5!sI%!%IB2;M!sm/c!vH&!wA1c!s`2!tO&N!s`/d!sJ%>d!wQ0!s<&!sZ,P!w;311!#>%%;DQ;EQ;FQ;GQ;HQ;IQ;JQ!%FG9!%<z%!{n2!sA+CO2S>e!{{0>e!{{-!s3+!wz0e!{{8!s{+DO2S>f!{C&g!ww&g!|04!sI&!#4K7!%<Z%S>!%[m%>i!wt&i!wt5h!|26!sj'FO2S>j!|48j!|45!s]+GO2S>k!|A&k!wn0k!|A0!sW'HO!%FY4!$yl$!$+Q1!$z%'rO2S>l!#gi:!sb'24!s0+!#ekF!sS$!s'$!#e$$!t<&!#gx0yO4Q>l!%Fn4p+01JO2S>mO1S>n!%E,%L!#wX3>mO!%Fq,!+%K2>o!#h8B>!t{$>!$<|L>mQ>!$<|&>!$<|&!tJ'!%Fq'!+%QE!sM$!u--!#hD&!se'2O<O<p!z9$4Q>o!%Ft%!+%]-!s6&O!%Ft9MO2S>p!#fg1!s7$!v_0pO2S>qQ>p!#V/-p!#Oq->qQ!#fg6p+0!}R'!%Ft,OO!%Ft3!+%Z1!s9&S>r!s0%!tE+!s5$!tG0r!tG2p+01!#4+%!%FtWQ!%Fo4;fO!%F<3>!yR$s!#g'2;d!#fo'!%Ek8e!wS%!sS%!%Ee&;b!s/&>sQ:V!se,!%EA:!%CaD!%AID!%>^\!%Cmf;u!$OzG;u!%<QS!%>OD!%;QD!#PH9;x!#OsD!#Q'WlQ!#bu%n!$D%$!#Q6'!t>F!%;gC!%:^,!uN;{O6!%:J2!#c]_!+NZ$!,0w$g!s+$h!s+$!%9kT;}Q;~!%9q/8O2Q1Ff8!#=50!%8{';!#>Z'f<!%9V0Q<2Q<!%7j,>t!#<7&?f8f7O!#Ru+!sK,Q>tQ1CfCQ1Ff9f:!}E$<4!sB%!s+V!%83sTO2Q!%8%:T!%8%%UfVf]f^fcp+0!#>;$NO!#SV$!#cE$j!s+$k!s+$l!s+$m!s+$n!s+$!%7Q;!s+$!,]L$!+S`$!,V%$s!s+$!,]U$u!s+$!#dM$w!s+$!%6n/!s+$y!s+$z!s+${!s+$|!s+$}!s+$!z=$3!#eC$!%61%!s+$!%4^$!#UU$!%5@$!%5R$!#Vb:;!s+$<!s+$!#Vn=!%56&9r!%562=O1O9Q=\!%/W,9q!%5A09OQ1s!s[/!t&$A!s23!s+/!tB%3AQ!$YF%`!%3p$!$jH;e!%551!zn%!$i~-f!%5:-!$ia/g!%5:09mQ!$\E-r!tH&!$\''u!s7%!s4&v!$[#,!s:'t!+KC$>u!s7'x!$[y,g0323!$[L+>u!&g}$Q<zQ<{Q!$Y:$!$VO/!$V@'=4Q=6Q!$Tz$=9Q=;Q!$Sv:9XQ9\Q!$Qfs:{Q9?!vb+=?!vb$!$6U]9p!%6`&>v!$CPF=@Q!$P[2!$Ot-!$B4$!$O$/!&XsC!$MI$!$JV/!$JG'=MQ=NQ!$I>$=QQ=RQ!$HD;!$;%%m!$;%}>!#Hy$<m!&Pa-!wQ'k!wQdQ!$yf_=p!$:L2=XQ!$Gd2!$:#DW!tN%!$:#6!x8D:2Q=TfaQ=B!$:$3kO2S>w!#Ta$xQ>v!&L|2=U!#TE$!&L|%!$F5$!$C?/!$C0'=dQ=eQ!$B#$=hQ=iQ!$A,::HQ!&B%&nfhO!+?+lHQ!&Av1>xO!&@l/>w!$h\$>yO!&?l0!s[/=o!s[1=n!s[&z!&AI'=V!&AI$>{Q>{Q!&AD$>{O2S>|!&@F&Q:TQ>w!&A6$>yQ1D!zI$!&A64>z!sB$l!sB$f0Q!sy%!sn/U!wp'!wEi!#Av+!#p+T!$qBC!#E],!$'#Y8BQ8E!sd-!&>dQ!&>^-!wq$9u!#C%,1Cf3Q8LO2Q!&>8A?!#~n'nO2fnQ1Af>fhO5!zik!|\]@!#gO+!#vH$YO2Q>!#zR1LQ1Kfl!#g`3!#{i2!$:G8!y4\>M!xb]!,|`0e!z<U:F!$08/Q2w!$x[Y!uz/>N!yI%6V!#V|%!#V=$Of3O3f5!$xIH!#3;'!wb/o!#lD5EO!,wk&oO2Q1Afof?fi!&EBs;Q=D!#Eh-P!#ESVn0112O01!%8c$f0!+Z'$3Ai3D2b!#HI$DOBOBi3E3sf!u#$3!u,%!%TcA!t#9!sJ%!sy%!sr%!s-;i3F3HN!t\%!v$%!+VK;!t9:Y!t9;i3G2R!wH$3Gi3H1!vu$3Hi3I2Hn!v5$I!t#$O!+Ty$!+Tw'1012!,`K%!t/$[!s+$J!sR$K!s+$L!s+$M!s+$!,{3Ai3J2IH!t<$!sh%5f0O!%fq$5o").
Qed.

  (* [comment removed for export] *)
  Lemma memchr_body :
    evt usegs POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 0x2adb4) fc None m (seg_rom usegs)).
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
  bytes_at usegs m (bv_unsigned a0) buf ->
  memchr_ok (bv_unsigned a0) (bv_unsigned a1 mod 256) (bv_unsigned a2) buf ->
  mem_inv usegs m ->
  evt usegs (memchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 buf m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2adb4) fc None m (seg_rom usegs)).
Proof. intros until buf. intros BUF OK MI. apply memchr_body; assumption. Qed.
