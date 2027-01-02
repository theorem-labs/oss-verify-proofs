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
Ltac2 kr_t_F_memchr () := KReplay.lz_vm "#$\TI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!tm>Z01C!uV@;bv_unsignedC;9OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW1P8F_memchr!sz&3NOB!t9~!t9/7A_bound!v\<3ad!sC=6of_natC!w\19Datatypes6length!t'=pow!wb@2!xD>t!te=moduloC!yC78eq_ind_rC9!w#q6Common8PropExec6v_addi!ysA7Z_to_bv!v@=sub!siA9bv_!z\%!|PG1K!~'D!{vBD!u%&_obligation_1!}N82eq!~x/!s@21!uj<7add_0!whu3Lib4StepD!~-'_!uB'addC4ELinuxProcessSemantics5Riscv3Sem5alu64K!sN@5Instr5aluop01!szA7Prelude4sext!zM~!zM$8alu!zO%!vtv8StepFast;sf_evt_stepC:!#4pu3Lib5Image5psegs!t3x!#5},;!s,%_post!vXw5Frame3mkRK!#6C;option02!y9~!y9$7seg_rom!{HHinstr08!v2w6MState2MSK!|NItree02!sSO1!w4D!#5%2!sH50!~<;?!s<2>!tO$!sE+:fetch_word!t2<4bool!#6;3!sF32!tPZ8is_ecall!tN=prod00I!xxM!tz>!sr$!#5bBDecodeC:d!s-$_any!#4W~t8sf_congTK!vaY>machine_result01I!snY=!sn'state00!}2N5!sRG;branch_cond!#:-J6bv_eqb!wF~!wF,1!#<eD2w0!#?x@6!#=W%!t~~t<sf_!vi&pc!#@#wExec3evt!~RB!#Am<3eqb!#Fq76!#Fq$!u+w7ZBridgeBinr64!#M>'_lit!t=~e6zr!t1$!v%24Znat5Nat2Z9is_nonnegC4!sK&9micromega9SatDivModCZ_mod!sP&!sW'!w#;>pow_po!t#'!#Fr74True!#QC=:pow!sf&!xW=list02I!u/5:ZM!s1';!t#%!vw$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!#=K<!sF%!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKin!#?==uni!t\?4kind!wX8!t|35!sJF3!sJF4K!ulL!te77EnvRing5PExpr!{BF3Op2!u38!sp27!sIE!zK>!w,$1!t[I3!t8E4!x^<8B!v<&!sH6!|S-CZ!sT$Checker_sound!sXA=!sX0!sR6!{C&4fi!#\'=6eqb_eq!#=UEnd!sKEnot!#>lF1!#KZ}6ret!#>?zStep@!#W7&lit_self!#OZ~Exec9b_addsext!#EPM4!tds4Spec6StrFun:!#Sx%res!#@\+7Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=impl!#IhJ<MemImageType7Segment00!tp?@r!uS,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;'!#KzF5bvmapI!#UYM0!u+E<eq!u[O8symmetry!t$IS!sT%ic!#lY~!#lY,8res_none!#:6H1!#LT{8evt_d!tW$!#<//!#gB&x0!#gv:x00!#_k|5munch!#`s}ivl!u4~wmono!t-w3Mem7mem_inv!t-{8bytes_at!y%83a!#Wc$!sA7no!#rf<7eqb_neq!|o~!|o/!#gR&tail!#AI<to!#v1$!}:4;Zify!~~&;rew_iff_rev!#ID;3nat!#Py=3max!t5B5mkrel!vw87iff_sym!#Sj=7inj_iff!t3Eapp!sK68ZifyInst@!#y=$_!v9%_eq!uJ<8max_spec!#3#8or!v->7div_mo!#{1=mu!w~=3di!#wL<=mod_pos!#|:$!ww<:comparison!#d^=!sL/2!{v8!#Vc$!#7Gw9LiaTuning9zify!#7M%!x%4!#O,27!wV85Fals!#<X/!ua27nat_i!#KR7!yX/7!{t&!#:WC!#W7%4!#Mi=3Pol!#Ny-!$#[5!#QnF6!#=K~!#=K0adable!vA+5Lists4List9nth_erro!#{qw3Arr<!t0+_l!$'m25Peano2lt!tK{9u8ro_read!#9mz2wa!#56=6inj_l!#bD>8inj_succ!#q?Y=ov!uV$_bytes!#~lIzext!#S3@:bv_extract!{O>N!#l~<!u,36BvBase@le!tx%_to_wor!w^|3zxb!t&{Azext!v='!uE$!t8w!#mO/load_goal!#SjM6!sRHmsiz!#8Xy!u8+?sf_install!u@$I!#YzC4cor!#tzC!sO,!#tEI9bvmap_set!ue~st7sf_refl!#:S;3fs!$:P<3s!#pw~ge5zr_bv!#>zG3!#C^79False_!#`D/N!#@\'Nat1N2le!u9~e:zr_mod_any!#<3~!#<3,5NOB_S!uJs!$=G6ndi!#DS;4la!y2y!#bz%A!#v|-_wrap!$9aM:!v<~!v<$!$96$n!$96t!wM6sltu!#I?<b2z!sC=ltb!#kVD3!|,~e:!u6%_b2z!x-N5!x-~!x-,sltu!#:bM:!vF~e;zr_lan!$#R$!#3N~!#3N+!#hi&mid!#W38iff!#ca>Mtrans_co_eq_inv_impl!#i%=!#dt4ff_Tran!$H[$!ul~!ul/Ab2z_word_zero_iff!#X'<ltb_g!#P?F9K!#To:2!vy86eq_sym!yg~e<zb!yg%mask!#UA@neg!$RU15!#Wx$PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#w7?!$%>/!#y&E5!u8<9add_assoc!$8OS2!#A-;4neg!$3D85proj1!#Qu'4Bool!s'$=negb_true!#\3/!sG,>!sG$f!#@>$ff".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.  (* [comment removed for export] *)
Open Scope bv_scope.

Definition memchr_entry := 0x27dd4%Z.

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
    evt psegs POST (ST 0x27e74 x5 (Z_to_bv 64 (A + i)) x12 (Z_to_bv 64 (n - i)) x14 x15 x16 x17).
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
    evt psegs POST (ST 0x27e6c x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 x15 x16 x17).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_memchr ()) [] "#&#[p%1p%2p%3p%4p%5p%6p'2g0000S10g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16!s2%7O1S18O1S19O1S1:Q!s%1g002YS1;g0034S1<g003PS1=f6O2Q1<f6g003nS1>Q19p,2a2O2S1?O2O2g004XS1@f7O1g006CQ1;Q1<Q1=Q!sT+0O2S1AO2S1B!sD%g0082S1CQ1Ag008OS1Dg008oQ11Q12Q!u''Ep,3bufO2S1FO1S1G!t=$9Og009lS1H!uk$!uc&IQ1HQ!uX%JO2S1KO2S1L!t=$!t^+?O2S1Mg00:JS1NQ1?Q1KO2O2!sI+g00:f!u-,1O2S1OQ!t7&3!t,$O1S1PO1S1QO2S1RO2S1SQ1NQ1RQ1QO!v6$TO2!v8&;FS1U!v}%;dS1Vg00=KS1WQ19g00>1S1XQ1?f9O2S1YO2S1Zg00>N!uz$!x>&?6S1[!u\+\O1S1]O1S1^g00?[S1_Q1^!u0%@>S1`!s4%O2O3S1aO2S1bO2!tO%A1S1cQ1:f0Q!tO$Q!tJ%:!u&%dO3i201bpB0120S1eQ!u/$!sQ'CQ1YQ1b!vK%!sB%0!s9$0Q!s{$!sN%f!xW$fQ!st%11z!st$1g00AKS1g!sN$ZO2!sY'ZQ1ZO3e!t+'=!vQ$AeS1hQ1YO1O6!tL->!s/$!sc$b!v{&BFS1i!tf+6g00D4S1jg00D\S1kQ!vk$EHS1l!v3$9Q1aO3S1mO3S1ng00F3S1o!tT$^!sA$O6!tg'n!s<$:eO3g00G\S1pg00IES1qg00JjS1rp,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fc!|?$!z<$!|w$!{i%p,1mOGS1sg00LVS1t!tO7f9p,2t1p,2t2!t[,!vc-A!x\'u!s;'!z~$vQ1df8f7f6f5f4!u3Y2t3p,2t4p,2t5p,2t6OOp,1F!t7'!|Q+[!s%$!s//!s2+!s%/5O1!s$/S1w!s/'x!s@02S1y!vU$g00N4S1zQ1:O1S1{p,1mg00NVS1|Q1qO1Q1_!|f$7O1S1}!t`$!tQ2!s//!sA/!s%%!}+$~!tR$20!th-2!tw0!s9%2Q1`Q1}Q22!}@$23g00P>S24Q1k!tV'!t,%!~6%25O1S26!tc'\O1S27O1Q1`Q!s<%!t3$2O3Q1_!s8&!t^$28!sI&28!t7%!{K$4S2:!sI$!s|$;g00PjS2<g00RHS2=Q1:Q!s+@g00S5!vf%2>g00SbS2?Q1:!xE%2Q2>O4S2@Q!s;$f6O2S2A!s;$Q!sM+2O2S2B!s{'>!s?+s7!sf+C!sV-gpO2S2D!tY1!s\-3!s\&!s8%Q1vO2!sL43s11!sM&O4S2E!t,-raO2S2F!uf7!se&f4!t00!|G$O2S2G!t[69!u9+H!sV'f9O2S2I!u6<5!sY+J!u9'dO2S2K!sR5t!tX'S2LO4O4O4Q1{!wv=!u6'!t0,M!tE,0O2S2N!t^68!sT+O!w|/!wL$P!u<<!th,QQ!u18!wm'S2R!u/$!s`+!t#$S!u6>p,2s2!sd+T!vC'u!xV90!sP+U!u5/!wx$V!t-<!zy,W!vS&7O2S2X!u?6!vl,Y!wJ%O4S2Z!#4~7!#3;'x!~$%[!~d,\O2S2]p,2fcQ!#4?$Q!#4:%O7Q1gg00TDS2^Q11Q1}O1S2_O1S2`Q2?Q2_Q23O2S2a!#;u$2`g00TfS2bQ1qQ1yO2Q2aO3d!sm%UhS2cg00VHS2!yn$e!sZ$!s9$hS2fQ23O1Q2d!sW%Q2^g00Whg00XHS2gQ1!y>$hO1S2i!tK$hg00Y4S2jQ!sD$Q2:Q2;O4O2S2k!t^&ig00YTS2l!t&&kO3dg00ZES2mQ!#E%&[kS2ng00]3S2oQ2<!{,=!s+%@Q2X!}<&BQ!#3#$DQ2EO4S2pQ!}v3MQ2GQ2HO4S2q!x>&:O2S2r!sG'!|y&f!uT$sQ!|]K!#4y&NQ!|'%!{v+Q!zT'!#At,;O2O2S2tO2S2uQ!{]'!{P2T!s_1CQ1A!s_%O2Q!{$%!zs+!zX'8O2S2vQ!z='S2wO4!z=$!yf;O2i221tpB0122Q1jQ1kQ1dQ1mO3Q1df0O5Q1p!yR$sQ!{0&!sq9Q1_Q!#;e53!s59!#;P-!s$3S2x!#;M&x!#:<$yg00^:g00^fQ29!#:j&=!#;,&!#F5$2z!#;h%27O1S2{!tY$~O1S2|!sO${Q2|!sO%}O4S2~Q2;!yq$!uK&c!z9%_XS30!w5$d!w>'=O2S31O3S32!}|7!uR2w!u?-33!s1,4O2S35!#@e5!~X-36O2S37n010!s#$20000S38!~i<Q!~T,yO2S39!~T'Q!~O%2]O2Q39O3dQ!~:'Q2fQ2y!~50!}s&Q!}n,~!}n'3:!}n'Q2l!s^%3:!}i%`E!z8$nQ!}Y6!}+/qQ!|i0u!|_1!z^&f0!z]=31y!z]$3!wk%Q!wf'g00akS3;O3g00bPS3<Q19Q2]Q1lQ2{!s2$}O3O3Q!s?,!wC$2;O2O3!w'-101Q38g00c5Q32Q2\Q34Q36!y7${Q2}Q1!v4$34O2!s1'6O2O9O4!sU$c!vc$cf0!vI&c!tp&2tQ31O3f0O!u0%!sA-!~i/=!~-$!sP'g00d_S3=!}%'!#5RFr!#5R7Q!#@G;v!sV&!#5]$!#3@%!{L$>!wo-!#4b3>O2O2S3?O2S3@!#5mKI!#5m<3@!#5PN>!#5P@;O2!#5M'!#5J&cQ1:f1Q35Q!|c3!z+:3i241KpB1124f1!wy<<!wy+S3Ag00f<S3BO3!y3&1=!#Qa%0!#Ws'Q31O2S3CO3S3DdS3EQ3D!#Rk%3C!#Rk%2cg00f\S3F!#Ql&!t@-!w;$G!wG%Hf0O2S3IQ3BO3!#S0$f1Q1=f0!#Q@$2cQ!sj+3?O2!#4p%J!sV$g00g9S3K!tI$H!tI+Q3Ff!u0%S3L!t#/0Q3Gg00gU!s-%iD!s-%jgQ1FO1S3M!#Xr&GO2S3Ng00kLQ1OQ1QO2S3O!sD'OO2!s1'QO2Q1SpB1000!s+%S3Pg00l=Q1IQ1JO2S3QQ1N!sS$I!s^,JO2!s<'KO2!sf1R!sK'IO2S3Sg00leS3Tg00mA!s|%f1!uI$000i252Ha!uU$5S3UQ3SQ3T!sf'!t$/!sF$Vp-0!s%+!vM$0g00meg00nES3Wg00o1g00o]S3X!sC$10FS3Y!s1&oS3ZQ!s%$g011NS3[!#87$\O1O2Q!sX$Q!sS$Q3\O2!s1'[O2O3O3g011mO2g012YS3]Q3WO1!s<$39S3^!s5$g01!t:'47S3_Q10f2O2f1g014UQ10O1O4S3`g0153S3a!s8$g015QS3bg0165S3c!s;'6`S3dg017?S3eQ3eg017_S3fg018?S3gQ!sQ&Q3dQ!sG$Q!sB%cS3h!sB7f4O6S3iQ!s`9Q!s[:5O6!sX<!soP6O6g019GS3j!u0:9kS3k!v\%:VS3l!xN$4O2S3mg01;9S3ng01;`!sI%<CS3o!sI$!zT$9O3S3pO4g01<fS3qO7O7!tY;7O6O7!sG$1zQ3eO1Q3b!uXP!u88Q!u3$Q!tc&!}r$rg01=FS3sQ!uD&!#V%%2S3tO4Q3qO7!ssBtQ3sQ3m!sS&!u$/!tiWrQ3sg01=mS3u!s7$mQ3tO3S3v!t\IvQ3nQ3p!t\+O8O8g01>P!s[,fO2S3wg01?2f0f2!#<{$Q3B!#<|&g01?df!{}$Q3BO!{H$@P!vQ%f1O3O4S3xi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x2!s4$:i2;4__p!sB%;i2<4__p!sB%<i2=4__p!#6[$=i2>4__p4!s4$>!#3o4Q1;f2Q1;f3!#h]$f4Q1Nf0!#hK%f5!#;W%!#hS&f2O2S3yQ1<f2f1!sA0Q1Xf2f3O2S3z!#6E$3z!sm&!#6G-pB1129!s+$:!s+$;!s+$<!s+$=!s+$>f0Q1TQ1MQ1LQ1BfDQ1?f;f=O8i2?7__arith!vC$?i2@7__sat18!s7$@i2A!s7&9!s7$Ai2B!s7%20!s7$Bi2C4cstr!s4$C!#;5${!#:t-3G!{O&|!x:$!vF+!#:d+1!#;d$}!sF&cQ10!v,$3S3~!#8}%4!#hK$0!sR$3S4!#>#'F!vW%S4!y@%S43!sX%Q4!sp'3f2O3S44!s>%g01@o!t@%f1n20!#?I&12!s-%0i2D1m!xM$Di2E1n!s1$E!u+&4!w6%D!s+$Ef0!#>%%AO2S45!z[&S4!#h'$0Q!s9$O3S47!#k$&VQ3;Q!#kn%Q!#ki&3!#;-$120S48!#kR3=!#kR&48Q!#jv$31!#@;%:Q31!sd$e!sV,3C!#l&'i!sc+6!#P4%3;Q1mO3S49Q1o!s4$!#j,149Q31!#j,$!#PR,!#DY:!s+%!#aS&?O2S4:!#FVP3>!#FV6BO2S4;!sL'!#FV6CO2S4<!z'$4=!#FV'S4>!#_#G>!#[9&4?!#Fc74=!#Fc%S4@!#FfGC!#Ff@@O2S4AQ2YO4S4B!#Fl,35!#TEM!#Qk,25O1S4CO!#T424D!#T4%4DO!{[$EQ!#hV'!#gq$4CO1S4F!#T5%4FO2O3Q2z!#gq$4G!#Sg&!u6$!vl/!v#>3!}5$H!us$S4IQ2VQ!u[0!#SE4!#Sj+O2S4J!#S1E4EO2S4KO!#S1035O2Q4K!#S124E!#S1@!u]$O4O2S4LO!#S1,!s^$4L!su$!#]o%!#S29!s+5@Q4A!{aH4?!{S2!{1$M!sJ'!{S7DO2S4NO2S4OO2S4P!{V-Q!{VB!}F&S4R!{O9P!{O+S!xN7s!{8;AO2S4T!{8&U!x[-!x<;O!#<<$2!#3h$!#]:$!#5i%p,2ra!#5k0g01AOS4VQ19f0g01B4S4WQ19g01BYO2S4XO3g01C>S4Y!#lb$!#6A'!#zN&!#}n%raO2S4Z!s9$!#58$V!vw$fQ!sw$!z[-4O1!#3V$[O3Q!s}31!t|%!ty&:!sr/f0Q!sY80!#7T%!s>,!#7[&!s8+!sZ/!#7i&4ZO2g01D`!s@'6Q1CQ4Z!#QY%hQ4Z!s;$3<!uW'!#7y%\g01FJ!s8&!#7}2!uk$4\Q4XO3S4]!tQ-!#8:7!yn/!y0/!~<&!x_&S4^!xb>!#4t3!#xP1P!#4l4_!#4l&_!#4l$`g01H4!#ar3Q!#ut14!#v<-!x6&3!#~@$4a!#5$%!ty'!un'!#3zF`O2S4b!#3z14JO2Q4b!#3z3`!#3zAa!#3z'c!#3z/`O1Q4c!#3zZT!#3zHR!#3z1DO2S4d!sJ'!#3z6E!{r%eO2S4f!#3w,g!#3wB!#5\$S4h!#3w8f!#3w'i!ym3!sK&WQ4;!#3_%jO4S4kO4S4lO4S4m!#bT@!#3g&!{D-!#3n$c!#Or$H`Q1AQ1RQ1?!$32%4S4nQ1=O3g01JGS4oQ2op-!#H#%!s2%i2F2mspB112F!w|$!sG,O1S4pg01KBS4q!s?%!sH%O1g01Ki!#J8'g01LGS4rO4S4sO4S4tQ3=!|2%4oQ3^g01LeS4uO1!tN5!tH%!#G'&vQ1cQ3^Q4u!|?%wQ!tH'!sZ5Q4pQ4tO4S4xQ3=g01MdS4y!sd'Q4v!s{'zQ4q!s=-Q4wQ4xO4S4{g01NQS4|Q4zQ!s4$OGS4}!sR0xQ4}!tP=t!sD+Q4sg01P>!s1$rg01PoO3!yk%O3Q3=O4Q1qg01Q`S4~!t0+1qO2O8Q1sQ4~!t401sO2!~5$m!~5H!#@a+!z~-!z@/!s+&!#Cb04nO2S50O2S51!#@l$52Q2VQ!zV$53O4S54O4S55!tRGS56Q4yg01RLQ26Q1:O2S57Q57!tG$_Q2^!$&d$58!s7$^Q1EO1!wi&59Q59Q2oi2G2ro!v{$GS5!#OU$DS5;i2H2rv!s5$HS5<i2I2fc!s5$IS5=i2J2p!s5%JS5>i2K1F!s4$KS5?i2L1R!s4$LS5@Q4qQ57Q5?Q1cg01S8!tb&AO1S5B!sD'>Q1cQ57O1Q4qQ1:Q5=!#9]$O1S5C!zP$_Q5<!{r$_!sK%58Q5;!s\$8O1S5D!s:$9Q5:!s:$9O1S5E!s:&2oQ5E!|V'O4S5FO4S5GO4S5HO4S5IO4S5JO4S5KO4S5LQ4|Q5@Q5LQ4}Q5AQ5?Q5K!s2$!tx$5JQ4}!ts&5I!zM$!tk$5H!sJ$!tf$5G!s2$!t^$5F!s2&2o!~'-SeS5M!t`&!s$03!zC%Q55Q4o!su$AQ5Ai2M1r!vs$MS5NQ!uf&A!s%$BQ5BO4S5O!zP+O2!sb$A!se$N!xa'PQ!w7&8Q!si%5OO4S5Q!s]%O1S5RQ4y!s]$P!sZ'S!t6'!sc$5QO4S5T!v?$SQ5T!v?'PQ5Q!us'NQ5O!s>'!tk%MQ5A!u]%S5U!uX$5RO4S5VQ4gQ4~Q5A!u%$O8Q1{!s6$8Q1{O2S5WQ4lQ54!u~'!u&&!|z+!u\,!tk&Q5RQ5VQ4i!s|'i!s|$2S!s|&2SO2Q4kQ53!u^'8Q5Ni2N1!{P%NS5Xi2O1l!s4$OS5Y!ut'X!ut,Z!ut$YQ5Z!u\'X!tI$!~'$[!uS$Q4IQ5!tk+X!tk,!tD&X!v|'\Q!su&!s/$!sd&O4Q2T!u8&2TO2Q4HQ51Q4y!z2$8i2P1a!to$PS5]!|>'8Q5CQ5DO4S5^!sx$]Q5^!zf'8!vW$M!|9$!yx%?!x_$Q31Q50!t$$0Q1!~[%1S5_!s{$0Q!#Ek%0O1Q5CO4S5`!t$$_Q5`!t$$!sH$5CQ5M!st$!t$$1WQ19O1Q1=Q4ng01TT!#GN&!#h'$U?!sw%4n!#ni%O7O7Q2UQ2U!ui'UO2O>Q2VQ2V!w~'VO2Q4j!s%$!xG%jO2O=O;O;!$@F$1F!s?$7p,1FO2!#G46Q4~Q!#G`0!$@|&fcQ4~Q2_!s1$O2Q1{Q1{Q5Wp,1mp,1m!t$$9p,1mO2!#E_+!s-&!sB$!#78'2OIO;i2Q5lemm!#mr$Qg01UnQ3MQ3NQ3OQ3PQ3QQ3RQ3UQ3V!#`r+!#lF%Q!#l?%Q3`Q!#km%!#gJ;!#d`?!#e=$tQ3mO3g01W^S5aQ3r!#dp%S5b!#hQZi!tGBmQ3sQ!#h4'S5c!#gb-!s`B5a!s`,O8O8Q3wQ3x!#ec$!#eW$!#eN$!#eF$!#e>$!#e6$!#d[,c!s+$X!#_v$!#^k$5d!#dm%<f1f2O2S5e!#MP%0f2f3O3!#c~'!#d+7f0!#e0%IO2S5fQ1?fIf7fBO5!#ch$!#c]$!#cR$!#cG$!#c?$!t0&DQ1?O3Q3KQ10f!#a+$@f0O!#g@$1f=Q1?f0O6i2R1H!s_$R!|8$XE!#~;2!#MY:!#?%%!#S:/!#>xBgg01YgS5h!~D$:g01ZAS5i!s4%Q!s/~!s/7!#?s$!#f=%!$7PI?Q1:fOO2S5j!$%-Q!s`$MO2S5k!#Jw$5l!#L:1R!$>6+!#L76S!#`%$S5mQ!$A[ONO2S5n!$%?<5m!$%?3!xI%!sH&!#Xx&PO2S5o!$$u2!#F/E!$Nv9>f=f<p!$Np+50f;f:f9!$NS&p!$NQUf4f3f2f1!$NE%!tk4f0!$&N-Q1;g01Z[S5pQ3]g01\;S5qO1p,1mf0!sF']YS5rQ1q!s<1_9S5sQ1qf0O2g01`YS5t!s5$Q1A!#NS&!ww'uO2i2S2m'!}2$SO2i2T2t6!s4$TO2i2U2t5!s4$UO2i2V2t!#qL$VO2i2W2t!#Y}$WO2i2X2a7!s4$XO2i2Y2a!sl%YO2i2Z2a!sl%ZO2i2[2a!sl%[O2i2\2a!sl%\O2i2]3a2!t[%]O2i2^3a1!s5%^O2i2_2t!#Q9$_O2i2`2t!#3:$`O2i2a2t0!s4$afCQ!}}'!}o~!}ok!{g+!}ePLO2S5!$3w$S5w!}e2Q!}eAR!xl'x!}eB5l!}M9x!}MC5j!}CmQ!}C~!}CJ5u!#XH%S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^O!{=+!{7%p,2t1!{+~!{+8!z{Wk!z{WKO2S5y!z{&z!z{+5o!zt?Q!zt'{!ztCw!zt9{!ztDn!ztmP!x0$!zw~!zw~!zwWp,2t2!zo~!zo/!zfWv!zfWJO2S5|!zf&}!zf,j!zf?P!zf'~!zfCz!zf9~!zfDk!zfmOp!$hq6!zi~!zi~!ziBQ1v!z_~!zVZy!zVWIO2S60!zV%61!zV,n!zV?O!zV&62!zVC}!zV862!zVDv!zVmN!zV:Q1v!zW~!zW~!zW6Q4O!zOx!zFW|!zFWHO2S63!zF&!$3#+5k!zF?N!zD%5O2S66!zIB61!zI96!zIDy!zImM!zI=Q65!zJ~!zJ~!zJ+!zBr!z9V!#4w%!z9RGO2S67!z9&8!z9,v!z9?M!z9%9O2S6:!z9C!#W986:!z9D|!z9mL!z9?9Q6!z:~!z:~fA!z1f!z$W3!z$WFO2S6;!z$&<!z$,y!z$?L!z$%=O2S6>!z$C8!z$9>!z$C60!z$mK!z$?=Q6=fI!z$~!z$sf@!yx]!yoW7!yoWEO2S6?!yo&@!yo,|!yo?K!yo%AO2S6B!yoC<!yo9B!yoD3!yomJ!yo?AQ6AfHfG!yo~!yoif?!ygT!y^W;!y^Q4d!yT&C!yT+60!yT?J!yT%DO2S6E!yTC@!yT9E!yTD7!yTmI!yT?DQ6DfGfFfE!yT~!yT_f>!yLK!yCW?!yCRM!yC&F!yC,3!yC?I!yC%GO2S6H!yCCC!yC9H!yCD;!yCmH!yC?GQ6!yA%DfC!yC~!yCUp,2t3!y>B!y5V!~z&!y5M!#@q&I!y5,7!y5?H!y5%JO2S6K!y5CF!y59K!y5D?!y5mG!y5?JQ6J!y3%fBp!%GXZ!y8rp,2t4!y09!y#WM!y#R!$K~$S6L!y#,!$`~?!$|5$6MO2S6N!y#CI!y#9N!y#C4d!y#mF!y#?MQ6M!x}%fAp!%MY_!y&hp,2t5!xz0!xqW!#?FH4h!x`,?!x`?F!x`%OO2S6P!x`CL!x`9P!x`DM!x`mE!x`?OQ6O!x^%f@p!%S;d!xc^p,2t6Q5h!xR356!uR>D!uR>4eQ4e!uP%f?p!%Ugp!uUMp,1mg01b:S6Q!uH'g!uH>C!uH?OQ4O!uF%f>!uH~!uH$!yv1S6RO3Q1;Q5pQ3]Q!$0e&p,1mO3S6S!sA$!$0e&!s<'T!s<$s!s<&O2S6UQ5t!s5&!$0g,S6VO2S6WO2S6XO!$|d$oQ6RO2Q6QQ6SQ6Xp,2MU!s4$TQ6Wp,2WM!s4$UQ6Vp,2MIp,3BUF!|A'!s$AQ!%^:~!%^:<Q5gOHeO4O2OBi2b3sfEpB212bO!$>%$b!s+$4!$=T$!s2-!s8+0124!yZ$cQ3AQ2dO3Q!%7d9Q3I!sF$!sZ$!%784J!sc&!%6x4L!s]/0Q3GQ!${z-|!s^%!${o2}!s=$g01bUS6YQ3~!$Uw'6ZQ6YQ41O!${]&42!sR$S6[!$Y#%6[!sH$4!sY'g01bn!${M>!tj$3i2c1x!s1$!$C0$0Q6ZpB1123!s+$cQ46!s~$7O1g01cOg01eBS6\!#7k%BO2S6]O1S6^fBfA!#8/%6]O2f?!$:h$g01eb!$Vl$fMS6_Q6^Q6^!$~D&g01flS6`Q1=!s\$S6aQ6a!uz$gIQ6_!vp&6_O1Q1DQ!$Lo&6_Q6_g01gn!s9%Q1Df!v:$Df0O1!t'%6_!%#1$g01hK!v#%!wW&!s+%c!tX$ag01hn!un$_!uw'\Q10f0!v3'D!s:$`!xh%!#4;$cg01iSQ6]Q6]!%>^%6]O2O<S6b!s|%Q6bO<!$K-$g01j@Q1=Q4<O2g01jb!x`$N!s9'!u8&!uz%4<O2S6cQ4<O3O!%+Y&4<!%?e-6cQ1=O3O2O2!s['NO2!z?$!$L?2Q!$L96_Q10f1O2!$L@+!$I~E!%3A&!$Iz@!wt&10f0f0O!yX%9f0f!zS$!$Hj'!$Hd%i2d!%,>%!sC%di2e3z!%,m%ei2f3H!s3&!%1w$CO4!$Nw:g01k<!%@/&Q6Y!y''Q!vH%1!s6'OQ1Cg01k]Q1Qg01l:!sZ'O2Q1R!y6%!|J&lW!sB%Q1gg01m>g01mdO!%@;'QO2eO3Q1Tg01nJg01nf!%AW'6deQ6dQ!$PXYg020N!wW85bO6!%9awr!%8l/S6eQ!$P60!sz96e!$Q2Dn!$PP,!$PRK!vX&5dg021!%4y%!{p&1=!zx$!$P?$;Q3yQ1N!%5Z$O!%5J;f0Q1?fJf8fCO!#8P$?Q1;Q5fQ1NfIQ!%zW$ei2g2H!zG%gi2h2H!%4k$!%5L$!#9;$!$Pb5f:O;!s0$!#9cAn0112001!%QN$!$P}$!sJ+0OB!#:W&i2i2A!s2%ii2j2HN!sf$ji2k2Hi!s2$ki2l3x1!$Fl$li2m3x1!$Fk$mi2n3x1!$Fj$ni2o3x1!$Fi$oi2p3x1!#5N$pi2q2x!sL%qi2r1!s~%ro").
Qed.

  (* [comment removed for export] *)
  Lemma memchr_words : forall (k : nat) (i : Z) (x5 x17 : word),
    Z.to_nat (n - i) = k -> (0 <= i)%Z -> (i + 8 <= n)%Z -> ((A + i) mod 8 = 0)%Z -> NOB i ->
    evt psegs POST (ST 0x27e48 x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) (Z_to_bv 64 CMAGIC) (Z_to_bv 64 HIGHS)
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
    evt psegs POST (ST 0x27e18 x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 x15 x16 x17).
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
    evt psegs POST (ST 0x27df0 x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 (Z_to_bv 64 (A + i + 1)) (Z_to_bv 64 1) x17).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_memchr ()) [] "#-Ofp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g01fMS10g021OQ10g0000S11g000NS12g0011S13g001OS14Q!s%1g0024S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<Q!s%'g00A1S1=!t>$1eBS1>g00>1S1?g003nS1@Q1;p,2a2O2S1Af4O2O1S1Bf5O3g002YS1Cg0034S1Dg003PS1Ef5O2g00:JS1Ff5Q1AO!sc$Gg004XS1Hf6O1g01bUS1IQ1=Q!uZ$:fS1Jg0082S1KQ!tE+0O2S1Lf7!sx$9lS1MQ!uN%NO2Q1EO3O1S1Og00d_S1Pg00IES1Qg00Jjp,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fc!th$p,2a1!v9$p,3bufp,1mOGS1Rg00PjS1Sg00LVS1T!tW7f7p,2t1p,2t2!tc,g00=KS1UQ1;Q1KQ1Lf8O2S1VO2Q!s;&J!v9,1O2S1WQ1M!xr':!xj%XO1S1YO2S1ZO2S1[!sa'?Q1Af8O2O2f6f5Q!t4,V!sj$5O1O2!t7,!s8'S1\f4!vKY2t3p,2t4p,2t5p,2t6OOp,1F!t1-!z~0?6S1]Q!s%04Q!s83!{@$^O1!s$%S1_!s1'!s5%`O1S1a!s6,bO2S1c!w{$g00N4S1dQ1<O1S1ep,1mg00NVS1fQ1QO1O7O3pB1000!s+5i203x17pB1120i213x14!s3$1i223x13!s3$2i232x5!s2$3i241i!s1$4S1gi251kpB0125Q11Q!}:-!{i$0Q1Bg011NS1hO3Q1GQ!|6%Q!{C$6CS1iQ1CQ1DQ1EQ1LO2S1j!s7'KQ1Lg008OS1kg008oQ12Q13!|7&lO1S1m!za%O2S1nO1S1o!|^%O!wK'!#3=%p!s6$:O1S1qO2S1rO2S1s!t6$!tJ+AO2S1tQ1FQ1AQ1r!yJ%!sD+!z1$u!sD$ZQ1Y!~X%v!s,%wO2S1xg0220S1y!um'>!zX&9O2S1zO1S1{Q!uz%!~x%1flS1|!t'$z!~R&S1}g01gIS1~!si$1!sr%O1Q1k!s]%O1!s?$0g01gn!s9%Q1kf!s>$kf0O1!t-&0f1f0O3g01hK!s1$2O3i261y!wp$6i271x!s1$7S20Q1{!sn$|Q1Ef0O2!s?'1Q1zO1g01hnS22!sI$!tc%1!uT$1f0!sP%Q1kQ21g01iSS23Q1zQ1zg00AKS24!sS$zO2O<Q1hQ1EQ!s9&EO2S25O<f4O4Q1}g00jgS26Q!x5$27!w='oO2S28g01j@S29!s9$!vs$;O2S2:O2g01jbS2;!wp$F!t-$:O2!v7'|!s7'S2<Q2:O3!xA+2:!tQ$!sO&2<!#6q$!xa$|!t4,<!s8%1g00kLS2=Q1W!xj$S2>!to'WO2!s1'YO2Q1u!|k/S2?g00l=Q1pQ!z7$2@!tt&1p!s^,qO2!s<'rO2S2A!si1B!sN'pO2S2Cg00leS2Dg00mA!t#%f1O3pB0!~+$82Ha!w\$8S2EQ2CQ2D!sf'rO2!t$+!sF$Fp-0!s%%!xD'1g00meS2Gg00nES2Hg00o1S2Ig00o]S2J!zx%0FS2K!sW$hO2S2LQ!s?&22WS2M!s1%3@!s-&aS2N!#6r&2OQ!s_$g010oS2PQ2PQ1h!}Z$2QO2S2RO3S2S!sK%!sC+2S2TO3!{4$1mS2U!xe$2YS2VQ2HO1!s?$39S2W!s5$g013YS2X!sh$X!t;%4US2Y!|M$f2g0147S2ZQ11f3O2S2[O4f1Q!sF&O4g0153S2\!s5$g015QS2]g0165S2^!s;'6`S2_g017?S2`Q2`g017_S2ag024?S2bQ!sQ&Q2_Q!sG$Q2ag018?S2c!sB:9GS2d!sB;kS2e!uA%<CS2f!|Q,gg01;9S2hg01=mS2i!sL%:VS2j!sL$4!wB+kQ!s9&5O2S2lO3S2m!ue$<fS2nO7Q!tM9Q!tH$Q!su,]!#6U&2!}T$pg01W^S2qQ2mO4Q2nO7O7Q!u]9!t1Bmg01=FS2rQ2g!sq&g018cS2s!s]7f5O6S2t!t>$1dQ2`O1Q2]!tFVpQ2q!tA,!srD!uQ:!tr96O6S2u!tOBlQ2hQ2k!tO&S2v!tT/!s~97O6S2wO8O8O8g01>P!sL,aO2S2xg01?2f0f2Q24g00UhS2yg00f<S2z!#5P$2yg01?df0f2O2Q2zO3dg01@P!yt%f1O3O4S2{i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#9J$=i2>4__x3!s4$>i2?4__p!sP%?i2@4__p!sP%@i2A4__p!sP%A!#4W4Q!#8B-1?!#;&$S2|!#7z&f2Q2|!#8?-|!|?$f!#83%!sI$3Q1EO3Q1Cf6Q1Ff!sC&f8!#Ab712<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q1PQ1QQ1RQ1SQ!#GE9@!#GE6!#F2,LfAO2S2}O2S2~Q!#Fc1AO2S30O2S31f?f>!s],2}!#Fi-S32Q1\f=!#F\lS33!#F_$!#EH$Q!#E;$Q!#E6,!#9[$fA!v{+4!v{$f4!u-$f5f7f;O9i2B7__arith!yC$Bi2C7__sat19!s7$Ci2D!s7%20!s7$Di2E!s7&1!s7$Ei2F3z18!s3$Fi2G3H!s3&Gi2H4cstr!s4$Hi2I3Hk!sl%Ii2J2AB!s2$Ji2K3Hal!yp$Ki2L2HN!s2$Li2M2Hi!s2$Mi2N2H!#FV$!sD%!#@z$!zj%!zb%!zZ%4Q10Q1g!zT$!#Fz5Q2Pf6!#Bu$!#Fy,Q1iQ1xg024cf9f3f2O3g01ZAS34Q1m!s%$=g00TDS35Q1mO1S36g026SS37Q!#Fs&Q1>f:!#;E$0SbS38Q1m!{l$39O3i2O1b!to$OO2Q!s}-Q36Q!sk2;!tn$39O!uH%O!{-G:!{-D;O2S3:O2!{',2:O2f9f8!sM,3:!#Na0\f7p!#NQq!zp<f0!v/<=!v/+g0271!sB0>O1f1f0O5g028VS3;!s;&Q1nO2g028nQ1Q!t:%L!s\%f?f2g02:P!v7&?O2O1S3<p,3BUFf1Q1yQ!sm%?!sm&Q1F!#H\%?O2!#G'$3=Q!#J3'3;Q1kQ1Fg02;kS3>!sa'21!s,%!#HyCQ23f?f?!#HZ$!t^$<Q1nQ1o!#Hl&!t@$?O<f0O4Q3=Q!#LD4@O2S3@O1S3AQ2PfB!#K@'!#HE&3@O2!ug$kfBO1!xU-3S3BQ!#LO>20Q3AQ21Q3@!uDKQ3@Q3@!u4&3@!uG$!td%!sZ$Kf0!tO,!sa%S3C!ti&!t2&0!t2,2P!t]$kQ3Cg02<MS3DfB!u?'!v@&!sa%2O<O<f;O4Q3BQ26fCO1!#H<&kfCO1O2Q27Q28Q!#L&-CO2S3EO2!#:a/3!#KT+!v^&EO2S3FQ3E!#:d,3E!#K}-3F!#K}8D!#K}%!tD%f!t92f!t82f!t7$Gf!t6-f!t51G!t52fFO2S3H!t0$>Q2?Q2@Q2BQ2EQ2F!#=:%!#Hi%Q!#Hb%Q!#H=$1O2S3IQ!#H&%!#B>R!#Ax?gQ2rQ2l!#Ax&3J!#An:3O6!#B;,3JO8Q2xQ2{!#@l$!#@`$!#@W$!y?$<!s+$?S3K!#?d&!#Ui%!#6h$Lf1O!#O/%!uT%M!#>o3?S3Nf0Q1FfKQ1AO2fKfEO3!#;E$!#;%$!#:v&P!#;/%2!s7$Pi2Q3z!#;^%Qi2R3H!s3&R!#;B$!#;;&S5cstr!#;/$S!#;B$!#;;&T2H!s>%T!zv$<Q3<O2O;Q1=Q35Q2W!#9R%OO1S3Pg02=1S3Q!#4n&3<!#N@'4Q38Q3OQ2GQ1mf2Q2V!s`&R!y-$3g00;FS3S!#eP$;dS3T!#8Z/@O2S3UO2S3Vg00>NS3WQ13Q14Q2oO1S3XO1S3Yg00?[S3ZQ3YQ1Eg00@>S3[!s4%!#3?$\O2S3]O2!#<P%35!#^2$3^Q35Q3OQ3^Q!u6+f0!u511<g02>6S3_Q1lQ1;g02>aS3`!s1%?JS3aQ1lg02?hS3bf0O1O4O3S3cO2S3dQ1ei2U2bsn10112700021112U00!t'%!uf'@Q1lf4!#Be$eO2S3f!#<E&S3gQ!vA$!#;F,UQ3]!|g$!sB&1Q3U!y|$=Q!uK8!sa%!z:%h!uV/dQ1e!ti7fO3i2V1z!tQ$VQ3SQ3P!x;03Q3RO3S3iO2Q3P!tG2f0!t$BW1o!t$$W!uP%g02@hS3jf3O1!wj'^!v>%!u&%kQ!v-,Q24!sD+!v\03O2!v^%l!#42$!sK+!t#%O2Q3lO3eQ!x8'Q!x3$Q!x-$Q3bQ3i!x&%g02BD!sX$6!v`-3V!vV,f0O6!wN&1EO2g00AeS3mQ3U!s[$!{%,@!t/$VO2!wv&g00BFS3n!x0+6g00bPS3o!sO%g00EHS3p!z{$;Q3\O3S3qO3S3rg01FJQ3VQ3Y!s>$O6!uZ%g02C!#>z'3r!ts'!wO$c!vP$US3sO5S3t!uv&!v9&tQ3lQ3^e!}=$G\S3u!#CD%!#I'?Q3Z!}9$9O1S3vQ1M!#hi,!s%2]!sA4]!s+-!#Ub$3wO1S3x!s2%y!s,%z!#h}'3{O1!s$1S3|Q3[Q3vQ3|!~:%}g02EXg02FDg00VHS3~!tr&!t&$40!#fR&]!#W%,4!s'$2O1S43Q3[Q!sL%!t=$2O3S44Q3Z!s;'xO1S45!sL&45O2O3Q3\O5S46!t%$6O1S47Q1Sg00RHS4!z1$!s+@g00S!#41%49!zb%!#ER$2Q49O4S4:!zw'2!s9&!sK,2O2S4;!st'!sd,s7!sd+<!sV-gpO2S4=!tR1!s\-3!t/0Q1[O2!sL43s11!sM&O4S4>!t,-raO2S4?!u_7!se&f=!u93s1O2S4@!t[69!u9+A!sV'f@O2S4B!u6<5!sY+C!sW&?O2S4D!sQ5t4!sQ+EO4O4O4Q1e!wn=!s_&Q1\!u640!vB62s8!vA-F!tD,!wF$G!u6<!tc,H!t?&31!t,7t!wo'S4I!u2$!sh+!t/$J!u9>p,2s!y^'S4K!t5&2~!xX90!sP+L!z5/!wz$M!t-<!zy,N!vV'm!#7B/0O2!#Gi%OS4Of4O1S4P!u_8!x@,Q!wm%O4!#u{7]Q!#u-+O2S4R!#No8S4SQ24Q35Q12Q3vO1S4TO1S4UQ38Q4TQ3}O2S4V!#9$$4Ug00TfS4WQ1QQ1cO2Q4VO3dQ24Q2yQ3~O2S4XQ!#^B%0VhS4YQ3}O1Q3~!sM&35g00WhS4Zg00XHS4[Q1!tn$\O1S4]!tD$\g00Y4S4^Q!sD$Q46Q47O4O2S4_!tW&]g00YTS4`!t,%4_O3dg02G0!tg$!uS%!#8@$oQ1;Q2~Q3qO3!#8K+sQ4P!#3p$[kS4aQ4Zg02H]S4b!yz$6!#m<%4!uY$^Q4bQ4cg02IFg02IoQ40!w]$4f0!|0=!s+%!#4Y&!#;:+KQ1LfBO2S4d!#TT-!|U'4;Q4<O4Q4=Q4>O4S4eQ!#3G@>!s`+@Q4AO4S4f!s@&AO2S4g!sV'CQ4BQ!~:'S4h!~=4FQ!}?,H!u,1?Q1AfBO2O2S4iO2S4jQ!|v%S4kQ!|l3K!sb04d!uR%LO4S4lQ!|3,NQ4DQ!{',O5!{,$!wv%1c!sd'7O2S4mO3!z|'!sM$mO4!#Q#&Q4ag00]3S4nQ4SO2S4of0g02J_Q4oO1O;!#DJ%3TQ31Q!#Fc,4Z!s/$<O2S4pQ4^!s4%f0!}M05!ui%qO4!sH+Q4iQ4qO4S4r!#EX'4s!#EX30!#EX&!sB&1Q3!#TG&!t=-Q3h!ss$Q!ss+VQ24!sH11Q3eO4S4t!{a&pQ4tQ4tO3e!t7&1EO2Q3mQ30!#B<71!#B<'Q3n!tg+6g00D4S4ug00D\S4v!t7$qO3S4wg00F3S4x!s9$!#B+-!tf/4w!tf$!t[$peO3Q!#AV'!xN&!yw/!y;/!xr1!yA%4Of!{m$Q!#5'1!#4d8Q3ZQ!#B:5]!#A}3!#BU03X!#A\'4y!s1,zO!#Az24{!#Az%4{!#@}$|g00P>S4}Q4v!#A0+1]!#M}$4~O1S50!#A^+!sy$2O3!#A[,XO1S51!sI&5!#A|$52Q3\O4S53Q47Q1S!|T1!~U/fQ!}}0jQ!#=95!w%Dq!v}0S54!$0&:]Q1`O1S55!v/+56O2S57!#988!zo$!#8}&4|O2S58!#8}&Q!#8x$4RO2Q58O3dQ!#8m&Q4YQ4|!#8h-!#8K&Q!#8F'!v7$O4O2S59!#8F&Q4`!s^%59O3dg00ZES5:!zX$pQ4aQ4n!vh4!s+5!#7;9CO2S5;!#7;F5<!#7;;4D!#7405=!#74%BO2S5>!x5,!s<$g02LDQ!#4%%O3O2Q!#B\;!#7E<3EO2O2S5?!#7;&5@!#7;A5;!#7;+5A!yD5g02La!te1!}O1!x{;O2i2X1tpB012X!#33,uQ4vQ4i!#<t$!#5H%f0O5!#3<+5!t#?!~P:4!~_4!#N&4!$8&44Q4~!{?'B!~U-5C!~h3!s$3S5D!~x&5D!}y%Eg00^:S5Fg00^fS5G!~R&!#MM-!s~$!~m01]!#N;$5HO1!sN-B!sN,13!ts$S5I!#CY0]Q4!tV$JO1S5K!td'LQ3[Q5IQ5L!td%MO4S5N!#3\%!vw&2y!#@~$_XS5OQ1;Q4qQ1[O3S5P!#Dj6!vm5]Q!$;C&S5Q!v85RO2S5S!sq6!#3N-TO2S5Un010!s#$20000S5V!#3_E5EO2S5W!#3_157O2Q5W!#3_25E!#3_AN!#3_'X!#3_-!s^$5X!#3_$`ES5Y!z{$!#3\6!~`/5=Q!~7/5?!}{6!}I/!}$7!#?]/6!~-%Z!}-4f0!},;!}$$6!xT%Q5P!#A~%57Q3pQ5I!s2$MO3O3!s?,4mO3!wP-101Q5Vg00c5S5[Q5PQ56Q5RQ5TQ47!ys$M!#kk%5RO2!s1'TO2O9O4Q5PQ2y!#I}$f0O2S5\!wT&!z&%5Z!z&$f0O3!tq$!sA-!un/8O2S5]O2S5^!sV,!#v4-!#5%/!s+5!#7~9FO2S5_!#7~E!#7{;5>!#7{/!#7x%E!#N_+CQ!#GV4F!t8%S5`!#7{J5`!#7h%!#7eB_!#7e'!y`B9O2S5a!sT%!#7h0!y@$f1Q5SQ!}H3!#x%:i2Y2KbpB112Yf1!x4<7!t=$!#3b$bQ2zO3g00g9S5cQ11!#El%5^O2S5d!#G8%!$/h$\S5ef0!sG&1[O2S5fO2S5g!sj$!#GD$f0Q5]g00gUS5h!s1$2M>!yQ$Q1=g01m>S5ig01mdS5jg02N`S5kO3S5lf0Q5lQ5cQ5iQ5j!s+$ip-0f0g0212S5mQ2DQ5mi2Z1cn0112Z0003!v4%i2[1e!tO$[g01nJS5nQ5kf0O6Q5mg02OFQ5m!$C%$212Ti2\3Heq!s3$\!#Km$g02Oe!#e,$O2dO3O2S5o!#G{$2yQ5eQ5]Q!ud%p!ud$Q!vK%5f!v@+Q5e!v~&:O2!|r%q!v711ZQ5hQ1Zg02PA!$AJ$!#{J+F!#{J,3H!#z%$5r!#{C4Q!#{>$F!#{>$F!#{>KFfF!~r%!{]$!#{>&3?O<f7O4Q5r!#{35GO2S5sO1S5tQ2PfI!#{335sO!#{3&I!#{315u!#{3B5tQ21Q5s!#{3K5sQ5s!#5/&s!#{3&IO1Q!#zs$IO!#zs@Q3DfI!tz'!#zn'I!#zn'BO4Q5uQ26fJ!#zn-J!#zn9JO2S5v!#zn1!s7$!vA0vO2S5wQ5v!#zn,5v!#y_-5w!#zn8KO2S5xO!#zq,L!#zq1L!t;1fLO2S5yfL!#zq,L!t80y!#zq2MO2S5zQ!#zq6!#zk4!$Cq$!#zf+!#zOYhQ!$Bh%YO2S5{!$>}&!s^@5{Q2rg01;`!sl$!sf%pO2S5|Q1;O3S5}!$A{,!#zw8!$;?,!tH$~!xR$Y!$Qk%f!#y$$!#z:/!s+$P!s+$Q!s+$!#yy/!s+$!#yp/!#3e$O3O2S60!#3D/a!$Ri$61!#3D$!{N&C!sH+!$<w%6!$?6$!wu%f2f1O3S6!$W'%S64!s>&1f0O3S65!sd,2f1O2S66!sd$S67!sX%Q67!sX&3f2O3S6!$=9%g01@o!t@%f1n20!#9S&120!#6N&]1m!}5$]i2^1n!s1$^S69!u/&6!$X:$]!s+$^S6:!#8e%lf;O2S6;Q1Z!u1%!$7w$1Q!s9$O3S6=g01cO!#3i+IO2S6>O1S6?fIfH!#:F%6>O2!#:Q/!$P`%!#>u0IO2!#>r-Q1\fEg01ebS6@!#4y%6?Q6?!#4c16>O2S6AQ6AO3!#4RB6?Q6A!#4MI6>Q6>!#3^%6>O2O<S6B!sh&6BO<!#8:+I!$4^3!uA$oO2S6C!#8A;I!#8A$I!#8AKIfI!#8A%I!#8A2:O4S6DQ6C!#8D/5vO1S6EQ2PfL!#8:,5w!#82%L!#8216F!v^DEQ21!s~$!#82JvQ5v!#82&v!#82&L!#82'L!#82EL!tz'!#82'L!#82'EO4S6GQ6FQ26fM!#85-MO!|Q$H!#885MO2S6!zh$J!#8;/6I!#8;1!sK%KQ6I!#8;,6I!#7%-6K!#7%'S6L!#8>/NO2S6!t:$NQ!#8A'OO2S6O!#8D/O!#8D1!sI$PfO!#8D,O!tA0P!tA-Q!s[&PO2S6RQ!#8G7!$475!$4,-!$NQBq!$3W+!$3&@!yN'1f0f0O!$da$<f0f6O1!#72k4Q!{N%!xc0!xT+6JQ6LQ!w6%6OQ6QQ!v2>!$7F6!$X}$ZQ11f!v}$S!$Xa-S6T!$7[Y3JQ2vO7S6U!$6q'6U!$6qG!y-%1Q1CQ3LQ1Ff0f1!xh%V!s:$MQ1Ff!t{&WO2S6X!$Ni4f0Q1AfUfO!$6n6!wNYfBO;!s0$Y!s6%!s2-Y!u-$Y!#:k&bQ3~!#H-+!#KH+Q5g!s@$!#K-,Q!#Hq-p!s^0!#Hf-q!s^11ZQ!#=3,6!#W/$!vT,!s=&2!s=&IQ63O1!#<p&Y!s7$5O!t&'66!sM$S6Z!#<`&Z!sH$8!sY'g01bn!#<Y>!te$6!#5]$S6[!tV&6Y!wP$6!s+$7S6\Q6<!t#$=O1g02QhfIf<!{@j3KQ!$<X&U!$<X$!xhrf;!$36$HQ1KfI!#98,1!#rZ+!#=q+LfJO2S6]O2S6^Q3WQ3YQ!$:z%!s_%Q!$:z%!#:#-_O2S6`O!#sB&!#s--!#>l&KO2S6a!#>o-S6b!#s$'6c!#s$26]Q6`O2O2Q6cQ!$>D$!sB/!sn0d!#6j%<Q6dQ6dO3e!tL-@Q1;Q6^O2!sv'3n!t'+6!#eP%6^Q!$5K'6_O3S6eO3S6fQ4x!sB$Y!s<$!zs%1<Q6fQ6dQ1<!#r56!s+;!#Yr&6bO2S6g!#YVP!#YF$G!#zh1!s=&J!#Y]:5xO2S6hO2S6i!#zx+6j!#Y\A6i!#jF&6!#z[B6aO2S6l!#YbH>O2!#Y_'S6m!#jL-U!#tuV!#e_-!#to$!#tY/S6nO!#e\26o!#hn%6o!zw%pQ!#tc-!$6e'1MQ!sd$!#hd+!sA/3y!sA&6_O4S6q!#tM/!v}/!v^86g!vK+!u{0!vI&!$|t/!s%,!#gy$S6rO1S6sO1S6t!uN+2S6u!#gIE6pO2S6!#S#%!#gI+UO2Q6v!#gI26p!#gI@!ul$O4O2S6wO!#gI,!s^$6wO3dQ5:Q!#oD%!#s}`L!#K--S6!{;$yO2S6z!|SWH!|S9K!#c2@LO2S6{O2S6|O2S6}!|]-~!|]C}!|]'70!|]7k!|JG?!|J/71!yM-!xi;!#ii%X!#58&lQ6eO3Q6b!#s]$!#8G&6h!#823]!s%65KO1S72O1S73!|^-74O1S75!#8a%75!|c$76O2S77!#8\96{Q!$vW'O2S78!#8R'79!#8R25xQ7!#d\$79!#8R25x!sn1!$|-&<Q7:Q7:!#8R6hO2!sv'3n!t'+!#8R'h!#8R+76O3S7;O3S7<Q4x!sB$Y!s<$!#8R'7!t7$!#8R7!y%/!xb86z!xb+71O4S7=!x=B!#5aE!$'X61!#w}074!x%/>O!#5t27?!s95@!#6/%7@!xJ%A!#6//5!#wE,!sd$!#6/+!$'w-!t:$2O3Q76O4S7B!#6/0~!#}aG78O2!#ll,!vQ-!#672]Q!#5r/7C!#5rE7AO2S7D!#5r16uO2Q7D!#5r27A!#5r@!uW$O4O2S7E!#5r-!s^$7E!#5rnM!#5r/7FO2S7GO2S7H!$&w87I!#5uAI!#5u8LO2S7!{-+!#5x06I!#4I$EO4S7K!#5@$L!xBCk!#r$<7H!#5hF@!#5h,O4S7M!x~+!x_;!#5h2|Q7;O3Q78!#5h+g02SUQ6y!#5j24!{r$N!#5>&N!{r%O!tO$!#5;2g02U<S7PQ1JQ7F!#=g;!s%~!s%\X!~^3!s$~!s$&S7QO2!vp%2S7R!$Y['!$=j$1JQ6xQ1rO!#]S$=!xs,7Pf0!s]&Q!s]+V!#8s/!wI%6xQ!t10SO2!#8^&yO2S7Tg02UZQ6x!$=s$!t10Q7T!t2+SO3eQ4ug02WGS7!y;%!#8}'OO3S7VO3S7Wg02X3!sD$Y!s>$!#9#+WQ7S!#9#8!|=E!{e/KQ6I!#;B+S7XO2S7Y!#5t0MO4S7Z!{w@!$=|H!s2+!s%742!x5,[!xH5\!s95]!#9E&]!|Q%^Q4}Q7U!$1q/17O1S7_O1S7`!#9:,\!#9U/1MQ5JO1S7a!sI-[!#9]&OO4S7b!$>55!#5VBQ7R!#5W27JQ!#5+$Q1eQ!vr+!#9k2!#9n$sO1S7c!ug+2S7d!#9sF^O2S7e!#9s17CO2Q7e!#9s3^!#9sAb!#9s'f!#9s/^O1Q7f!#9snN!#9s0g!|o%h!#9p9i!w@=k!#9i6MO2S7j!sL'!#9i1M!#9i,kO!$=eP1KQ6M!|O/lO2S7m!|O+S7n!#:46h!$=e$7o!#:7AA!#:7/O4S7p!}>'d!#:7D7UQ7GQ7VO3Q7R!#:7/Y\S7qg00akS7rQ!~O$!#9q5[CS7sg02[`S7tQ1EQ7lO2!u]%u!#H8+v!#H8/7sQ7t!$,-&!u@%EO2S7wO2S7x!s?&7YO2S7y!ss'zQ!sk&1Q1E!#7C3sQ7t!$-%'7m!v0$1O2Q!tR+V!sb&7X!sb8!$tW%!t9%{!s]/!#8//!sQ&Q7X!sR'|O2Q7yQ5hQ7Xg00iDS7}!t3$!#rZ&M!#rZ,5z!#rS$7~!#rS;M!#rS$M!#rSKMf!$7m%fM!#rS2>O4S80Q7~!#rS/6MO1S81Q2PfP!#rS,6N!|s$kfP!#rS182!#rSB81Q21!s~$!#v8JM!{w$!#v8$M!#rS&P!#rS'PO!#rSDP!tz'!#rS'PO!#rS&IO4S83Q82Q26fQ!#rS-Q!w|$84!#rS5QO2S85O2S86!#rS/85O!#rS0!sK%7Q85!#rS,85!#q8-87!#q8+88!#rS/RO2S89O2S8:Q!#rS'SO2S8;!#rS/S!tD1!sI%<fS!#rS,S!tA0!%Mr+S8=!s[&TO2S8>Q1!%#g8!%>+22GQ2HQ2I!%K,$!%J;+2QO1S8?O2S8@!sB'RQ2LO3S8AO3Q2UO2!#p8&O3S8B!#p='!#ov[!%#{94O6S8C!s[<t!s@<!s=:!%D^G!$,@/wO7O7O7S8D!%F=Z!%&}E!%Ew'8E!sVBkQ2h!%'U,8FO7S8G!ti,!tR[g02\=S8!%-:$i!v&'kO3S8I!$0\%!#X[+3S8J!$1KG8J!vn2O8!#u:H!s+$?!s+$@!s+$Ai2_4__p4!s4$_!{361Cf2Q1Cf3!|;$Cf4Q1Ff0!$1r&5!#;z$S8K!}v&1Ef!s6$L!%Ex$1O2S8MO2S8N!sG+Q1KQ1?!%F=$S8O!#=g,8P!#8-$8P!t-&!%FR?!%FL/!s+$_f0Q1vQ1tQ1sQ1jfYQ1AfPfSO8!#qKj!ue$6Q7xQ5hQ1EQ7}Q1EQ!#8k$!#6$/!#5q'86Q88Q!#4S$8;Q8=Q!#3O9!$8E{!%QT,!$8rF!$7wJ!x9%EO2Q2A!$7lo!w%%!#N:%zQ7|O3eQ7qQ7wQ7YO2g02\`!s3'O6!#OA$^GS8QQ!#B=$3S8Rg02_3!s6&!st,8RQ7|!#r]>!#Fj>!#D^,!#Uz%g!#QW/8S!#KG3jQ!#Fb$S8TQ1eQ!#D~A!#O><]!#O53!s>14yO1S8U!#Nt38V!s95W!#O/%8W!#3x$Xg02`\Q8Q!$Z?5!sf$!#Ny,E!sA-U!sA&52O4S8Y!#Nq/!ue%!vq&!#Hb,!#HQ77uO!$eV/8Z!#aS9!#N^+S8[O2S8\!#NaE8XO2S8]!#Na2dO2Q8]!#Na28X!#Na@!u]$O4O2S8^!#Na-!s^$8^!#NanO!#Na/8_!yy%`!#pGU!zr08_!zr1a!#al8N!#pc@OO2S8b!#O0'!w}%c!#O0P8b!#8G-!$ub%!#O,$8e!#O,58`!#O,$8f!yZ1k!$Tn2!y,;!#Nk-!#32%mO3Q7u!$eE0!z=&!sl9Q!$eEM!#`-,7_!}>3!s$3S8g!}N'g!}N%hQ5FQ!$de'!#YG'7`!}G8E!s<'5I!#lJ%!s/$!sq%iO4S8j!}X&!uV&!$^N%OQ1;Q8SQ7wO3S8k!}+4!uD'6rO1S8l!u#/mO2S8n!sX74Q8lO1S8o!sS,pO2S8q!$cf18r!}wGhO2S8s!}w28\O2Q8s!}w4h!}wBj!}w+t!}w0hO1Q8t!}w$!$ca6!{C/!z\/!zK3!|~/!#RB&!{B$1!#VX/!$c:P!wj+r!$c+'8\!$cE+8i!$cE,8\!$cE68rQ5[Q8kQ8[Q8mQ8p!$c@%8i!#O\%!x;%u!s4'p!$cC%8kQ2yQ!$c918a!yD$!$c9<!#3p$!#4x'Q!#4x-!#4+-!sm,!$cPdR!#6,0!%{/$8w!#6,cv!#6,0x!#6,8Q!#6,:89!#5{/!#5xQ9!#5x-y!#5x,!#5u6w!#q2@!zM,y!zM:Q!$d#&8nQ!}a3!$d#<`3KalpB112`!$d$7!x{2P!x{@S8z!$T5$25!#Tb&EQ7xO3S8{dS8|Q8{!#\m&x!sD$!$T5%!#^A/!t@2S!t@4S8}!tC$S8~!xD$90f0O2S91!$al-1!#]`$6!t23!xq$1EO2S92!$bo-90!t_/f!#79$S93!$bh08~Q5hQ8~g02aHQ!tV$!#]x+S!#]x,8<!#]x$94!#]x;SO1Q21!s,%!#]xGSfS!#]x%S!#]x2DO4Q94!$bh5TO2S95O1S96Q2PfV!$bh395O!$bh&V!#^/197!#^/B96Q21Q95!u9KQ95Q95!#4T%95!#^/&V!#^/'VO1O!#^/BV!tz'!#^/'V!#^/'OO4Q97Q26fW!#^+-WO!$bh8WO2S98!$bh198!#\`0!s7$S99Q98!#]~,98!#\c-99Q!$bh7XO2S9:O2S9;!u@$9Q1EfY!$bk1Y!t>1fYO2S9<fY!#]x,Y!t;0!&+l2fZO!$cr$!#QI4=!|W,^!#6a/9=!}t%!vB%9=!s1+!|p$9!&,F'!}@-`O2S9?!sj/@!sT$!#U=0!#Re~fQ11!~Y%9A!#RpG9A!#RpS7N!}x%7N!$cfCi2a!%_$%!$Ik$a!#S1S3O2S9B!#4T-8~!#4$%C!#4L$69Q6:f0!#5l2UO!#7-7S9!%aP%3S9E!yE'D!yE$S9F!#4Y+V!$_/3VO!$_/%9G!#4`;!}'$1!s,%!#4`GVf!#mN$1fV!#4`2GO4Q9G!#4`/98O1S9HQ2PfY!#4V,99!#4N%Y!#4N2I!#4NCHQ21!s~$!#4NJ8Q98!#4N&8!#4N&Y!#4N'Y!#4NEY!tz'!#4N'Y!#4N'RO4Q9IQ26fZ!#4N-Z!#4N9ZO2S9J!#4N2J!#4N2JO2S9KQ9J!#4N-J!#39/K!#4N8[O2S9LO2S9MQ!#4N'\!#4N1\!#4N1\O2S9Nf\!#4N,\!t;0N!#4N2]O2S9OQ!#4QCaO2S9P!#3h-Q!#4T/QO2Q!#4I7cO2S9R!s_/S!#4w%T!#4L11!$\}7!#kf-!#f7?!#g/$l!s/'k!$p`&!tG,UO3S9VO3S9WQ2q!sO&!s^+2kO3S9XQ9UO3!$`yG!#fv$S9Y!u0&!wO&Kf0Q1Kf!tH0!yD$[!v3%!$]T$S9\!|@/!#eX-S9]f0fcQ1L!$}s%!#a0:!#5'S!tq+Q1LQ1Kf!&LD1!wy'VO2S9^!u6/_!#Bk'!sb+W!sF/`O!}z%!#K3T3hO2S9a!$%V89b!#JoLf0!#Fr-!#Jk1S9c!#Jn%WO2S9d!#Jq8!#>M$e!$%{&9f!#JwT9:!#Jw,9g!#Jw,S9h!#Jz59a!#Yq$9i!#J}D!su$!#J}+S9j!#Z9-n!#Jg:!#GH$!#9W+W!#9W3W!#9W'k!#9W;W!#9W$W!#9WKWfW!#9W%W!#9W2HO4Q9k!#9W0:O1S9lQ2PfZ!#9W-!#Q>$k!#7:$!#9W-m!#9WClQ21!s~$!#9WJ:!x+$!#9W$:!#9W&Z!#9W'Z!#9WEZ!tz'!#9W'Z!#9W'SO4Q9mQ26f[!#9W-[!#9W39!%%I1!s7%!v/&MQ9!%%A,Q9!%%B/9M!#9B8\O2S9nO2S9oQ!#9B']!#9B1]!sm,Of]!#98,]!t10O!#982^O2S9pQ!#98CbO2S9q!#3<-r!#98/r!#98:dO!#Pu39s!#92o!#y5'!#8l$tQ2qQ!#x~,!#8SFuQ!#8S/?f0Q9Z!#6S%?!#8A&v!#z0-!#8A0wf0fdQ1A!#8Az?Q1AQ!#7N$KQ98!#4T-x!#8'+!sL$1KfX!wm/yO2S9zQ!#8-X!#\;+LQ1Kf!$iZ,S9{O2S9|!#V#$}!#\>b9|!#8N=!#8K%X!#kB@YO2S9~O2S:0!#\HL9a!#8/&:1!#8/6}!#\':7{!#7o&:2!#7oMg02c0S:3Q9yfWQ9e!#8t3zO2S:4!w$$:!&cI-LQ!x8$:6O2Q1\!vZ0:6!#[v/!#8y'X!#8y3X!#8y&:7!#8y;X!#8y$X!#8yKXfX!#8y%X!#8y2IO4S:8Q:7!#8|0~O1S:9Q2Pf[!#Y,4~!},&k!#6g$!#9+,::!#9+B:9Q21!t-$!#9+J~Q9~!#9+&~!#9+&[!#9+'[!#9+E[!tz'!#9+'[!#9+'TO4S:;Q::Q26f\!#9/-\!xQ%<!#920nO2S:=!#950n!#7d+oQ9n!#95-n!#8&/o!#8&'S:>!#98/]O2S:?O2S:@Q!#98'^O2S:A!#9;/^!ss,pf^!#9;,^!t70p!t7-B!yq&_O2S:CQ!#9>:!#JU&:!&\s&9S!#9#:e!#9#4:E!#9#0S:!%%5:!$7vD!%$O,!#Y#\!#K='9UO3S:G!$55&:H!sdA:G!$6=/O7!$3dHS:I!uf&!%%j$!va&Z!#<m$9Zf2O!#[s-!#:7+:J!%%p$ef_!$|-A!#:9Sf>g02dbS:K!}v'@Q1;Q:5O!&i9$Q!#Yp$:4!%#v$:LO2g02e;S:Mp-0Q:Kg02f5S:N!se0!#5e1!#;?%{O2S:OO2S:!$Ay$!t01P!t0&Qf0!z`'{Q1AO3S:RQ:Rg01Q`S:S!tD$RO2S:TO9i2b5lemm!&dQ$bg02ffS:UQ:4O1Q:KQ:L!vx$z!{^$O2Q!u''Q:NQ:QQ1DQ:!%4@$f0Q!t4$Q:TO9!ss+h_S:V!#7v&Q!#5Y$!~f0!~W+:=Q:>Q!}N%:AQ:BQ!|T;:DQ:F!&XH0!$AE1!#Vi$OQ2TO3S:WQ2L!$A2%S:X!sS&:X!$A>+O3!%2T1!%2J$[O4!&Bw}!&as$!&1m%2S:Y!#C-'t!&_WD!$>w+g02i?!tSU9t!$7\M9V!%8H/O7S:Z!$>NO>!s+$?!wz01CQ8Lf3O2Q8NQ:K!~%$?f2Q1Kf3!#B<,:[!{K%!#6r&:[f2O3O2S:\!$=Q?!&\}%f0Q1wQ1LfeQ1Af\f_O6!~\qO2!~,$ic!}$'y!}$$!~&'JQ:6Q!'$P'g02j=S:]Q11!#eE2XO2S:!#WS-:!$0V$S:`!#eN$:a!st$`!st$S:bg02jYS:c!s9$M!y`+1S:d!|vj!#k,C!#jnJ:dO2!#KLA!#7p%:d!#j+>S:e!weT3O!%Mq%Q:bQ:a!#JB+J!wE0Y!#<Z5f!w1&!&]`$=Q11!#w[$3S:h!xN,!#J2'[!#\t-S:i!sd&j!sY$!#{F$!#Wj&!t^%g!y&&1k<S:k!so,Z!#]e0!yS$!'/d%Q1!#d$$S:lO1S:m!sq'iQ1Kg01k]S:nQ1Ng01l:S:oQ!tT&O2Q:j!#Nk%!%:X$lWS:p!sE'!#B?%!t~%q!#<F+!uT/\!uT1r!sT&s!sd%:s!t6&!t/'2lBS:tQ!sN&!t/$!u0$2S:u!#BE&N!t/0!%6v0:v!t/&w!#=q$:w!#9w%!t/,iS:xQ!sN&Q:l!v%'o!sy,^!sy1y!}?,!sl+mOS:zQ!sA'!sl+!tg/!%i4/S:{!sQ&{!sl'Q:oQ!s<'!sa2`!sa1|!sK+:kQ1JQ!#hJ'!sw$m!tJ,!#VQ%S:}Q1KQ!xA$!t4$}!x<'1J!s3,!tV,p!s;'Q!x429T!vl&~!wu&~!wu0Q:t!sI'Q!we29!xG%S;0!wN%;0!wN0Q:x!sI'!wI0:E!w23Q:z!s<+!w,0!};-f!};5;1!sY%;1!w5/!s<'!si5g!si4!w:0!sM'h!sM6!|q'7Q!|q%;2O1S;!#7p'!sa'i!sa/S;4!wh&7Q!tg$4!ss$!wh%!s3+!wh/!s;&!}%&!uZ%5!}%4!t8$j!t81!#R;$S;7!sd%;7!t+&!x2,!sI&Q1F!u;&2S;8!x=&7Q!t&0k!t&19!t&&:!xT&:!xT4!sI&Q;2!|w1!st$lO2S;!'8X-;<!tX&!xn0!s<'!sj+!t`/m!t`1!#~{$S;>Q;=!xi0!$#<&!sd1nO2S;?!yT4@!xg'!',|%;A!#6I,Y!xV&BO!#^-'W!x<&1Y!uV$!s\'CO2Q1Z!x7,S;DQ:p!sF,EQ5~Q1v!sC'FQ:t!sC,G!xZ$!$&>&C!s4'!#Kz%1Z!w10S;HQ:x!sc,IQ;B!tk&;C!vm-S;JQ:z!sN,K!sN,1ZQ1W!sN,L!s_$!s=%!{k+LfvO2S;M!#4%2!sA$wO2S;NQ!#4$-;N!#4$,!s3+!{>0N!#4$7!sx%xO2S;O!#3P%!$Yx%;P!#423!sI&Q!#8q6fyO2S;Q!sj&R!zf&R!zf5Q!#4<4!sg%zO2S;S!#4F6!s<'!#8M3f{O2S;!#5p%;T!zF0T!#41/!sT$|O!#3t+!#\k'}!#\k3}O!#\k%;U!#\k;}O1Q21!s,%!#\kG}f}!#\k%}!#\k2nO4Q;U!$6y5~O2S;VO1S;WQ2Pp+01A!#\u3;VO!#\u%!sF&!#:q,3S;X!#\xB;WQ21Q;!$'XKQ;VQ;!$'Z%!tK$O<!tj,!#\{$!tw'!#\~A!sM$!u--!#]+&!se'!#]/$yO4Q;XQ26p+01B!#]/,!s6&!$%l6!sA%2S;!$5~1Q;!$6#1!s7$S;ZQ;!$6%,Q;!$6&/;!~_$!#oS3p+01C!s;%!#]>%p+01D!t?1!s9'!tA-!s9&S;[!s0%!tE+!s5$!tG0[!tG2p+0!sE%1!$n<4!wz'!s%:2GQ2Hg02n5S;\!#T43!$n\'!s%-8?O1S;]O1S;^O1S;_O1S;`O1S;aO2S;bO3!sm9;`O2S;c!sE,!s<%^O2S;d!s:1]O2S;e!sg,8@O3!s$'Q!tu,!tl';aO1S;fO2S;g!sB&;b!tS3;dO3S;h!sF'eQ!'<6$!#VB$!#V~'T!#Vp,;i!w$$!#Vk'!%b?2!s+/!'<?%4!%bU%9O2O4f2!%bi/7O2f:!%bf+!'<W$!sj/!sL$6O2f5!s2&:!sl$3!sF08!sl3O4S;j!#X<C]!#X<X!%xd'NO2S;!$pA';l!#b_e!#Y>%6O2S;!';s&!$tB:<O6O7O8S;n!$rpC!s=8g020NS;o!tzV!$>V$QO2S;!';a0O6!tZ,!$26D!#eE%!uj$3wO2S;qQ2kO3Q9UO3!$2''g02naS;rQ11Q;p!sU&4~O2O3!s3&5HO2S;s!$2@'O8S;t!v3YQ!v-W;k!u{2S;u!u~I;s!$4b+!uX&!'Bd&3X!uX-1!~p$v!uX0w!uX[!zgD3J!xnBlQ2hQ;!#ie/!tZZu!yFO;qQ9V!y0-!vQ4x!vQ%l!vF0x!tjD!wh@v!xJ0S;y!suC!yXXm!yX4z!$}~Z!#348=O6!xCBkQ2hQ!#f7'O7S;{!wcI!%vI%!vA,|!'EL$!s$,!#e1Li2c4__x!$|M$ci2d4__x5!s4$di2e4__x!%nB$ei2f4__x7!s4$fi2g4__x8!s4$gi2h4__x!#l#$hi2i5__x1!#B{$!'=V$!$}j&!#>MF!#I{,f4O2S;}f;!#LP+~Q;2Q5m!#Gr%!#K@+Kf6f3O!#TG-!#Sa&f;O2f9!#N>,<0Q:l!sj+S<!#`-&:!#K|'f;O2S<2f8!#Km-!te$;}Q1Ff4!#KD0<!$@F,9!tY$!#ZY-Q1KQ<!%#q$!tP+3!tA,EO3S<!&18&!$Sn$!tj-5Q1CfBQ1Ff8!u:$!#B^%f8!#KL,!s+P!#i_6c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$!'b@$!%$b%f0!wf%p+01IO2Q1Ff;!#=7$<6fJfQfIfXfPQ1Lf;!#Ed%IfWf@fOfVf\f]f^p+0!#E|&!#e{$Bi2j!$P{%7!s7$ji2k!s7&!%%T$ki2l3z2!#kH$li2m3H!s3&mi2n3z25!s3$ni2o3H!s3&o!#fX9oi2p2r!#wq$pi2q2q!s2%qi2r3H24!s3$ri2s3H!$RZ%si2t3H!'2i%ti2u3H!'G#%ui2v3H!'GE%vi2w2r!sL%wi2x2q!s2%x!s+$!#hC$Gi2y3H1!u]%yi2z3H1!u?%zi2{3H1!u2%{i2|2r!t2%|i2}2q!s2%}i2~3H1!tr%~i303H1!tr$30i313H1!t@$31i323H1!sZ$32i333H1!tr$33i342!'4N$34i352q!s2%5i362H9!s2$6i372H!w?$37i382H!t}$38i392H!t|$39i3:2H!t{$3:i3;1r!s1$;i3<1q!s1$<i3=2H!tx$3=i3>2H!tw%>i3?2H!tv%?i3@2H!tu%@pB!%~B$012`Q7PQ:fQ7NO2f0!#q/%Tf2O1O3O;Q9g!s;,!#Zg+WO2S<7!#[P,<8!sM,!s+$`!s24`!tC0!#{S$8z!%}|$!$fQ:91!%~y-!$eb192!&#X-!$eO-93!&#X08~Q!$Xl,9C!s^%6[Q6\Q9EQ1IQ9FO!%{S39_O2S<9Q!%zv;<7!&@Q$<:O2S<;!t?&OS<<!%i>29_!%yr&<<g02oDQ!$Ky+!vd+!#cK,9^!t$&=!sd&!#T},!uf&<:!uf&!&oK$!t9+:!sa%O2S<>O!%G[0<;!#5,%<Q<;Q<;!&oH%<8!t,,!x[/!$73'@Q1;Q<9!%|//!uH'!%j[&<9Q6eO3S<?Q4xQ<9!%{y3<?!sx&<=!vm$!%|%V!sg&8O2S<@O2S<A!$<wb<8!#c/$!$<w>V!$<w:9!tW$B!$<m'S<C!$NAO9x!tA%!$r&:<A!$r&I!so$!#;J$!%Q''<D!$=:&q!%[CY]!%$P5!s8%5HO1O1S<EO!%$M2<F!s95G!%$`%<GO2O3S<H!%mX/!%Z^-!sd$!%$e+!sA0E!sA&6_O4S<I!&r06!s+5!yO'!{`$!yA;!w|'<DO4S<J!%3<9!%$T,<KO2S<L!%$CE<HO2S<M!},%!%$C+qO2Q<M!%$C2<H!%$C@!uk$O4O2S<N!sx&]Q4`!s^%<N!%3<Zk!|R]:a!|B59dQ9fO4S<O!{r/!$VN7!sq0!&_X0!$V,$S<P!{'&!w4;O!%lA0<@!%{'$<;!%1C0!xD&!sl9!%1CB]!{w:!%<,3!s_04Q72!{n1Q!s3/RO1!s$AS<S!|F'S!|F%TQ5Fg02og!%v_5!sv$!%dK/18O!%wB,!tK$!%29+1M!uY6!%}o-!tP%U!%2_%<U!tP%VO4S<W!}1&!vr&!&o]%30YS<X!$~1%<BQ1\O3O1S<YQ1cQ8n!%1h1<Z!|KGTO2S<[!|K2<LO2Q<[!|K4T!|KBW!|K+\!|K0TO1Q<\!%1h;!#3aD>!#3a>!{k&!{-'!%1aI<Y!%1=%<L!%1V+<V!%1V,<L!%1V6<ZQ5[Q<YQ<KQ1bQ8m!%1V%<!#kq&1bO2Q8uO9O4Q<YQ!%1K-!x'+9e!x'&!%1P0!sF+!#:Z%JO2!sN/!%11d[O2S<]!#@K%O2!#=pb1KQ<!$-+,S<^!#>$DZ!#>$;LO2S<_O!%19Z9L!$Wj,<`!#>5@!#@z/^!#5m/!sJ&!#>E9!t#$!#>E0!%1I1!}B6!%1I;3A2K1pB113A!%1H'!xs+:0!~@+a!%0y%!yw%!#Ul+=!s6-!$Fm&\O2S<bO3S<cdS<dQ<!&C<$1Q<b!#I4+<X!%1A29n!#FO$e!%g:$S<f!%0q1!t4%!#J:,!sj/!w~$!#Gg+1S<g!%1$-<e!tI2f0!sT1h!%1209nQ5hQ9nQ7}Q9n!#y9+\!#y9,9N!#y2$<i!#y2;\O1Q21!s,%!#y2G\f\!#y2%\!#y22MO4Q<i!#y2/:?O1S<jQ2Pf_!#Jz,:@!||$kf_!#xr1<k!#xrB<jQ21!s~$!#xrI:?Q:!'k2%Q:?!$Vl&_!$Vl'_O1O!$VlB_!tz'!$Vl'_O!#xc&XO4Q<kQ26f`!$Vi-`O!${K8`O2S<l!#xZ1<lO!#xZ0<lO2S<mQ<l!#xZ,<l!#w9-<m!#xZ7faO2S<nO2S<!$i/,b!$i/1b!t>1fbO2S<pfb!$V|,b!t;0p!t;2fcO2S<q!t0$!%gjE!%f{O!%dsD!%cRfQ8I!$KWG8I!%b|k!s+$!%bt68KQ!%b0-8O!}v%8O!%aohhQ1Af_fb!%aopS<r!#5?19n!#4a0s!&~T%317S<t!sQ0:!%68-<uO1S<v!&nr'!%@0%!{5$!%7N0<w!#YI%1!#g5%2yQ<u!$W1$<x!t0,<wO1S<y!#61%1000g031RQ<uO1f0O4Q<x!#Yo$f0!t6&_O2S<z!#7j'1O3S<{!$7g+!sA,O3S<|O!$1',`!$1'3`O!$1'%<}!#6w;!zz$1!s,%!#6wG`f`!#6w%`!#6w2QO4S<~Q<}!#6z/<nO1S=0Q2Pfc!#6z,<!$4R$kfc!#6z1=1!#6zB=0Q21!s~$!#6zI<nQ<n!#63%<n!#6z&c!#6z'c!#6zEc!tz'!#6z'c!#6z'\O4S=2Q=1Q26fd!#6}-d!yE$=3!#7$5dO2S=4O2S=5!#7'/=4!#7'1!sK%6Q=4!#7',=4!#5n-=6!#5n'S=7!#7-/eO2S=8O2S=9Q!#7-'fO2S=:!#71/f!#711!sI$;ff!#71,f!tA0;!tA-<!s[&gO2S=!sE$!&hAJ!%2BP9W!#~t0Q9XQ5|!%1kO!tV&!ua&KQ9!$Qz,!s6$\!#HC$3!#57-f0fl!+Pf$=>!#4jj!tQ,:|!tQ2?!tQ&!%1/,K!$Mu%!&a%,S=?O2S=@!sc/!$x7<!%0_L:}!#J5?aO2S=A!#J88!z1%bO2S=BO2S=C!#JB%S=D!#JET=B!#JE,=E!#JE,S=F!#JHA9r!#JHM!t&$!#JH+S=G!#JK,!+2Y<!#G&$!#7#+a!#7#3a!#7#&=H!#7#;a!#7#$a!#7#Kafa!#7#%a!#7#2RO4S=IQ=H!#7#/=BO1S=JQ2Pfd!$@z3=BO!$vq&d!#7/2K!#7/CJQ21!t-$!#7/I=B!xD$4Q1!s]$!#7/%d!#7/'d!#7/Ed!tz'!#7/'d!#7/']O4S=LQ=KQ26fe!#7/-e!y\%M!#7//!#5n$N!#6}0!%Pw+=9Q=!%Pl-=!%Pl/=!%Pl+S=O!#6r/fO2S=PO2S=QQ!#6r'gO2S=R!#6r/g!ss,=fg!#6h,g!t70=!t7-S!yq&hO2S=TQ!#6h79YQ9]f0fm!%?-D!#4^T=@Q9Q!%>R4b!#4F-UO2S=VQ11!#XWdQ1Kfc!t&/WO2S=!%-c,O!#XlD!%>@'bO2S=Y!#4i>cO2S=ZO2S=[!#4i'\!#4iUZ!#4i-]O!#X06!%>6F!sa$!#Wj7!#4ELb!#4E,<p!#4>%^!#4>;b!#4>$b!#4>Kbfb!#4>%b!#4>2SO4S=_Q=^!#4>0ZO1S=`Q2P!}L$!#4>1!%68&!}i$!#4>0a!#4>C`Q21!t-$!#4>JZ!wq$!#4>$Z!#4>&e!#4>'e!#4>Ee!tz'!#4>'!#3r%bO<O<f^O4S=cQ=aQ26ff!#4A-f!sM%d!#4A0PO2S=e!#4A0P!~j,QQ=P!#4A-P!#30/Q!#30,f!#4A/gO2S=!s'$hQ!#4A'hO2S=i!#4A/h!ss,Tfh!#4A,h!t70T!t7-j!#4A%iO2S=kQ!#4A8uQ9wf0fn!%;-D!%;$Z!#3|$lQ=E!%:s1!#39$mQ!#4=j!'u^/S=n!#4:O!s+0!#f$6=n!#epDc!#ep:=4!sY%!#em3!%:?7!s`0n!#Ag/!%:6/!#3rBfdQ=WfbQ=[!#4n3mO2S=o!{O%p!u^1X!u^/S=qQ!'@5'1>Q=mO1S=rfe!~}3!sw$s!|t'!'@@C=rQ=s!~kKmQ=m!~k'mO2O<!~:,=b!'@@-c!#6Q-q!#6Q%t!#6Q;c!#6Q$c!#6QKcf!''&$1fc!#6Q2TO4S=uQ=t!#6Q04O1S=vQ2Pff!#6Q,=6!#6I%f!#6I2w!vWDvQ21!s~$!v\K4Q=4!v\'4!#6I&f!#6I'f!#6IEf!tz'!#6I'f!#Ca'_O4S=xQ=wQ26fg!#6F-g!yu%y!#Sj4Q1Kfg!#>{-zO2S={!#c|1!s7$!y{0{O2S=|Q={!#6h-{!#5W/|!#c|7Q1Kfh!t?/}!sH%1!#UP/iO2S=~!tT3~!tT3~O2S>0Q=~!tT/~!tT/>0!tT8fj!tD0fk!#eL1k!t81fkO2S>1fk!#8<,k!t501!t52fl!t,&!#eIE!s%+!%3w1!$\?-8A!$\;$UO2!sM4d!$\}3e!$^G+SQ2L!$\x$S>2!sf8!$^V%_O2S>3Q>2!t5;e!s/&8@!sy&!&O^1!$^-&!$]_6ZQ11f4O2f2!$\M+!$]975!$]9$!sJ+3!$\}-!$\xCb!$OGOw!$QhGi!s2$mQ:YO3S>4!#h''!#iFW>4!%5w1!$Ps88O6!+p{G!ufQ!t:99!$R/Cl!u~0!#\D$:Y!%g1$3S>5!v1b5!v11;|!uqG8E!$W4e9V!tC'!$Uyo:!vpC:YQ2hQ;!+wl,!$UvN!$[u'!$UmU!s+$!+LS$d!s+$!#o\H!#4P+;Q1Cf!&/K%f4Q1?f3f2O2S>6!#7%,>6Q1EO2!'uL$!sZ&8!sZ&1Q1?f4Q:[O2S>7!s[/7!#6O,f!#6N-DQ1E!$UY$!sA$7Q1Kf4!#=C-Q1Cf<Q1Ff6!'ni&!sO$5f6!$SPE!$S>B!#qk9!tc$!,,$,!#:z&q!#Fj1!tY%!#hK$!sR/fqO2O2f6!s1$Q1kfsO1f8f7f9f;f<fkO!#dt-!%?2/i3B3z!$QM$3!sE%vpB!'RCS!#AX$!#>m/!#>^1=gO2S>8!#<q0!#Z-,hQ=!#Z/,Q=!#Z00h!#Lm+>9!#<i/h!s;%!&d+,iO2S>!&d+0i!sp,kfi!#<e,i!t40k!t4-!#k$&jO2S>!sE$!#<k%=Q;!$Wk$!#AG%;;!s1+1NO2S>!%S,,;?!$[H/!#tm%!%f4:oO!#uI->?!%,[%!ss$>?!%T0:q!s\1!&,c$S>AO2S>B!tF0!%3c-p!s\1C!%/[%!#FG&>@Q!%39-!s|&O2Q>AO!%&q/!s@$Q24!'v5$O2S>DQ;5e!|T$Q>BQ1FQ>A!sc'5ng01nfS>E!tW,r!tW1F!u5&GeQ>G!%+x+sO2S>H!%%x%!%+x0tO2S>IQ!%+x->I!w=&Q1J!s3'S>J!u02IQ1NQ>DQ:q!t}&!w0&J!}=%>J!sk'5nQ!u$&LfuO2S>K!sx&LeQ>LQ;AQ!%0y,Q>DQ5~!sx$v!s`'!%/g%>MeQ>M!#5R&!%XZS!$rrWmQ2qQ9U!$g'&>N!$rj-!t69!%YjD!%Y/Fh!%Y/0!'\'P!|~%!#q\+3S>O!$fL+6X!wt,1Kf!yV0!%1o%>P!+bm$!#7D:!%Y_$zfJftO!$^a$B!sz0y!sz/!%:M%>Q!,Ob%epB213!$^$%!s+$!$^L$!uG$3=!s+$>!s+$?p!$]F/!%O48i3!,&'%!$b/$3C!s=$!%Z{NIQ!%Nm'9!'1h$S>RQ:~Q:cQ9TQ:d!#7F?>8Q>9Q!#6@$>;Q><Q!#5F$!%L7`~Q>R!#[^';!#>9$IQ:hO1!%:|,!%E],f!#['/>!%5D$S>!#^6%1!w}$!%Kb'!sg'!%Cp$3O!%9&+Q1Kfe!sq/!#3:1>S!#300S!~C'>T!~}2!%6n&!%K26=zO2S>U!tr&V!y6&V!$l]0:tQ!sI&!%8{7Q=}O2S>W!sk&X!#89$>XQ1!%8|1!sI&!%J]8i!vU1Y!sQ%1!%91/!s<'!%JX7j!sg1Z!sQ%>Z!sg,oQ!s<'!sa2k!w-5!%JU'!%B;'!wD0;>!wD0;>!wD'1J!s3,!wL/!s;&!wL3;@!vT&[!wA&[!wA4!sI&!wA4JQ!#<G%S>\!sk&]!wA&]!wA5\!wA6JQ!#;u%S>^!w58^!w55>A!vv&A!vv0A!vv0JQ!#;E%!vj0KQ>H!w/,!#=>11KQ>!'cY,S>_Q!#=N/_!#<i&1J!s3,!{M0!&d8%!%IV4>K!s~/`!uh&a!w7&a!sr&!{R-!sI%Q!%ID4;M!sp/b!sp&c!w<&c!w<5!sI%!%I=2;N!sm/d!vH&!wA1d!s`2!tO&O!s`/e!sJ%>e!wQ0!s<&!sZ,Q!w;311!#>%%;EQ;FQ;GQ;HQ;IQ;JQ;KQ!%FB9!%<u%!{n2!sA+CO2S>f!{{0>f!{{-!s3+!wz0f!{{8!s{+DO2S>g!{C&h!ww&h!|04!sI&!#4K7!%<U%S>!%[h%>j!wt&j!wt5i!|26!sj'FO2S>k!|48k!|45!s]+GO2S>l!|A&l!wn0l!|A0!sW'HO!%FT4!$yl$!$+Q1!$z%'oO2S>m!#gi:!sb'21!s0+!#ekF!sS$!s'$!#e$$!t<&!#gx0yO4Q>m!%Fi4p+01JO2S>nO1S>o!%E$%L!#wX3>!uF$!%Fl&!+%K2>p!#h8B>oQ21Q>!$<|L>nQ>!$<|&>!$<|&!tJ'!%Fl'!+%QE!sM$!u--!#hD&!se'2O<O<p!z9$4Q>p!%Fo%!+%]-!s6&!%Fo:MO2S>q!#fg1!s7$!v_0qO2S>rQ>q!#V/-q!#Oq->rQ!#fg6p+0!}R'!%Fo,O!%Fo4!+%Z1!s9&S>s!s0%!tE+!s5$!tG0s!tG2p+01P!t?&!%FoVQ!%Fj4;gO!%F73>3O3S>t!#g'2;e!#fo'!%Ef8f!wS%!sS%!%E`&;c!s/&>tQ:W!se,!%E<:!%C\D!%ADD!%>Y\!%Chf;v!$OzG;v!%<QS!%>OD!%;QD!#PH9;y!#OsD!#Q'WiQ!#bu%k!$D%$!#Q6'!t>F!%;gC!%:^,!uN;|O6!%:J2!#c]_!+NZ$f!s+$g!s+$h!s+$!%9kT;~Q<0!%9q/8O2Q1Ff8!#=50!%8{';!#>Z'f<!%9V0Q<3Q<4!%7j+>u!#3x&?f8f7O!#Ru+!%87+Q>uQ1CfCQ1Ff9f:!}E$<5!sB%!s+V!%83sTO2Q!%8%:T!%8%%UfVf]f^fcp+0!#>;$NO!#SV$!#cE$j!s+$k!s+$l!s+$m!s+$n!s+$!%7Q;!s+$!,]q$!+S`$!,VN$s!s+$!,]z$u!s+$!#dM$w!s+$!%6n/!s+$y!s+$z!s+$!z'%|!s+$}!s+$~pB213!#eC$!%61%!s+$!%4^$!#UU$!%5@$!%5R$!#Vb:;!s+$<!s+$!#Vn=!%56&9s!%562=O1O9Q=]!%/W,9r!%5A09PQ1p!s[/!t&$A!s23!s+/!tB%3AQ!$YF%a!%3p$!$jH;f!%551!zn%!$i~-g!%5:-!$ia/h!%5:09nQ!$\E-s!tH&!$\''v!s7%!s4&w!$[#,!s:'u!+KC$>v!s7'y!$[y,g0323!$[L+>v!&gx$Q<{Q<|Q!$Y:$!$VO/!$V@'=5Q=7Q!$Tz$=:Q=<Q!$Sv:9YQ9]Q!$Qfs:|Q9@!vb+=@!vb$!$6U]9q!%6`&>w!$CPF=AQ!$P[2!$Ot-!$B4$!$O$/!&XnC!$MI$!$JV/!$JG'=NQ=OQ!$I>$=RQ=SQ!$HD;!$;%%m!$;%}?!#Hy$<n!&P\-!wQ'l!wQdR!$yf_=q!$:L2=YQ!$Gd2!$:#DX!tN%!$:#6!x8D:3Q=UfaQ=C!$:$3lO2S>x!#Ta$yQ>w!&Lw2=V!#TE$!&Lw%!$F5$!$C?/!$C0'=eQ=fQ!$B#$=iQ=jQ!$A,::IQ!&A|&nfhO!+?+lHQ!&Aq1>yO!&@g/>x!$h\$>zO!&?g0!s[/=p!s[1=o!s[&{!&AD'=W!&AD$>|Q>|Q!&A?$>|O2S>}!&@A&Q:UQ>x!&A1$>zQ1D!zI$!&A14>{!sB$m!sB$f0Q!sy%!sn/V!wp'!wEi!#Av+!#p+T!$qBC!#E],!$'#Y8CQ8F!sd-!&>_Q!&>Y-!wq$9v!#C%,1Cf3Q8MO2Q!&>3A?!#~n'nO2fnQ1Af>fhO5!zik!|\]=!#gO+!#vH$ZO2Q>!#zR1LQ1Kfl!#g`3!#{i2!$:G8!y4\>N!xb]!,},0b!z<U:G!$08/Q2t!$x[Y!uz/>O!yI%6W!#V|%!#V=$Pf3O3f5!$xIH!#3;'!wb/o!#lD5EO!,x8&oO2Q1Afof?fi!&E=s;Q=E!#Eh-Q!#ESVn0112O01!%8c$f0!+Z'$3Ai3D2b!#HI$DOBOBi3E3sf!u#$3!u,%!%TcA!t#9!sJ%!sy%!sr%!s-;i3F3HN!t\%!v$%!+VK;!t9:Y!t9;i3G2R!wH$3Gi3H1!vu$3Hi3I2Hn!v5$I!t#$O!+Ty$!+Tw'1012!,`p%!t/$[!s+$J!sR$K!s+$L!s+$M!s+$!,{XAi3J2IH!t<$!sh%5f0O!%fq$5o").
Qed.

  (* [comment removed for export] *)
  Lemma memchr_body :
    evt psegs POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 0x27dd4) fc None m (seg_rom psegs)).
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
        F (Z_to_bv 64 0x27dd4) fc None m (seg_rom psegs)).
Proof. intros until buf. intros BUF OK MI. apply memchr_body; assumption. Qed.
