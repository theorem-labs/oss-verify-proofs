(* reloc-zl14c 0e98c2e7d6af2d686488b601bd3b66a8 *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode SysStep InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanCtrlProps AsanEmbed.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.AImg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.AProto OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ABase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ABytes OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.AKit OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.AKit2 OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AModelFacts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.APrimFacts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ASecFacts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ADepot_iface OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ARep OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ARepFrame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.F_ammap OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.F_apoison OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.F_apoison0 OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.APoisonR_iface OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.F_aalloc2 OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.F_aalloc2g.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import LiaTier0U.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_aalloc2s () := KReplay.lz_vm "#$ktC99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4LibA5ExecF9footprintI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z00!wIu3Lib4Step8rw_cellsC:!xUtUnpW5AsanW4AImg5asegs!x3>Z!wf/!vH24list02I!v$x5Cells4cell00K!t1~!t1%1C!{R@7Z_to_bv!v&B!yl35Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!wJ@1!xx~nW5ABase4ablk!tt<3add!sC<2le!{uy8RunConst4ATOP!v{83and!}b/!w>/or!}^w!#6%,3rng!wa~!wa'8ablk_lin!t:~!t:'7AIMG_HI!xx=pow!vs~cF4evtFI!#8>9?!s<2>Riscv!sE+=machine_state!#7Lz6MState2MS!t-y5Frame3mkR!wL=mul!sC=div!yA~!yA'9AINSTANCEK!#<;B2!vGu6Common8PropExec7seg_romI!#7I@0!ypK<MemImageType7Segment00C!t,;3app!#83<of_natC!#:f}:cells_size!xj~nW6ABytes<!#@3&_app!xL|7RunDraw:atop_rangeI4!w&&9micromega:ZM!s1';!w?%!tR$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!zt=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op201K!uqA1!vX<8B!uJ&C!y%@CZ!sT$Checker_soundK!#C-:!#J6<4bool!#L_-!sF81!tZA=!tZ0C!z?<4findC!ts78eq_ind_r!#<r~F=evtF_step_acc!#N;H9bvmap_setK!#PFC!#H=AD!#H=%_obligation_1K!tTH4tree02!sSO1!#:]C!y+>pro!#EV4!#8d,nat!yK?!se$!tO=!se$2!sEA1C!#AbZemory_access!#BOY>!#BO&resul!#<MM!t[3!tT%_report!#I,|StepF<lift!u$&F!v\ZCinterp_eff!v`&es!|6A3Sem4exec!zZA5Instr5instr06!sRHmsize04K!tMEcor!{V$!xZh!sn[!xZ21!#DJ~!#DJ$6v_addi!#3{@9bv_signedI!vgJ0!}0[ov_read_bytes!tdA:bv_extract!#_R?!~dL6BvBase@le!tM%_to_word!tUA6b!va$!ugZ@range_meets_vvar!z@j3!snj2!#Hg~6c!xU%!t1x3Mem3le8!t+}8load_u64!#cx}@!#Jk'!{}$!#M?~ls7cell!t2~ells5csize!w[}2wa!}fA;bv_un!#4}$!x#~D!t2'_!#C8&!#3'=!#BZ1sext!#8I~!#8I$9b_add!t:$!#7SY!#G+&!#=y$!#?~~9stepF_gen!tzZ:fetch_word!#KnA2!t0Z8is_ecallI!#@SL0!y#BDecodeC:d!s-$_any!u3,5Lists7ListDef6Forall!#7Vv!#Lk,6acc_in!xY~pF=rng_acc_litZ'!#QE73and01!#Ok75proj1!#a6<leb!#\y<leb_le!w%C1!#HP~F<sf_!#Pq'!#G6M5!sRG;branch_cond05!#4<H6bv_ltu!#6%x8!uj$ast8sf_cong1!t6~Fast<sf_!u{&pc!ys84True!yt:6!#Va$!yu>tb!u7y7ZBridgeBinr64!#:_'_lit!t?~dge6zr_litK!#b:L2!#]tC5Psatz06!sOK2!tLN1!#c`?3!sD@1!#c`E8!sJF5!sJF3!#a:H!sMJ5!#bSD7!#zC=t!#5j=tb_ltI!#5jA0!}m~Fast?sf_install_load!t=~!t='load8_direct!t=~Fast=sf_addr_ztobv!#cc;trans!tY~Fast6!tY$4!t4~Fast7sf_refl!#<8~FAeff_fp!x7$_intro!#[MD3eff!#=w~epF;sf_acc_conv!#=vM8!sRHaluop01!#=C~!#=C,T!#`eD5alu64!$19?3!t|u!#LY28alu!#]~$!t9~!t9%5v_a!#>`=4land!x9N:!u$~!u$&7!v;$!tdJ!zK%:!#ECS2!#~\;4negb!#EaLeqb!z4E2w!$8d<3eq!#C&~dge9zr_land_l!#tu'4Bool!s'$=negb_true_iff!#8:73no!#=#<7eqb_neq!s`89False!#Ey?7div_mo!sG==mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#CsM3!#DpJ4!#AV=3Pol!#D%G7!#BCD5!$;u75!w]$!$@8=3su!zR~idge>zb!zR%mask_l!#5^~!#5^'sub!#5@M2!#5@~!#5@,subC3!#aW$7tactics<f_equal_help!xSE4!#Bb~!#Bb'1!#:J~!#:J+d!#d3~F!#d36!$'#v!#:r8!uR{!$@4%6w0_lit!$8b~W7F_ammap>!}s$align4096!#=BM3!#IB~!#IB%btgt!#G[z!$Y0$evtF_done!#Q`@ge!yr~!yr&6v_slli!tW=shiftl!#5QM!$YzI4z!#m-~!#m-'8alu!uX$!y{N9!#D?S6!#AR5>negb_f!#@R$ff!$7k59SatDivModCZ_mod_nonneg!s,&!{Py9LiaTuning9zify!zD$!#>lE6!t\y!$L0%ivl!#3~~W9F_apoison<!s,%!$^v%!uJ~5munch!t0~e5wmonoC;!vV~:F_a!sF$2s7CANSEC19wpiece_ok!$_S~!$_S$4!v]~eB!$#r'transport!vj~!vj8=disjoint_img2".
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::= lia3_u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* [comment removed for export] *)
Local Ltac Stdlib.micromega.Lia.lia ::=
  first [ zify_prune_relevant_nog; zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker | Zify.zify; xlia zchecker ].
Local Ltac mem_after_store ::= mem_after_store_fast.
(* [comment removed for export] *)
Local Lemma outside_In8 : forall (W : list ivl) x lo hi, outside W x -> In (lo, hi) W -> ~ (lo <= x < hi)%Z.
Proof. induction W as [|[a b] W IH]; cbn; intros x lo hi H HI; [tauto|]. destruct HI as [E|HI]; [injection E; intros; subst; tauto| apply (IH x); tauto]. Qed.
Local Lemma sub_fp_cover8 : forall W W' : list ivl,
  Forall (fun iv : ivl => (snd iv <= fst iv)%Z \/ Exists (fun jv : ivl => (fst jv <= fst iv /\ snd iv <= snd jv)%Z) W') W -> sub_fp W W'.
Proof.
  intros W W' HF x HO. induction HF as [|[lo hi] W HP HF IH]; cbn; [exact I|]. split; [| exact IH].
  cbn in HP. destruct HP as [HE|HP]; [lia|]. apply Exists_exists in HP. destruct HP as ([lo' hi'] & HI & [H1 H2]). cbn in H1, H2.
  pose proof (outside_In8 _ _ _ _ HO HI). lia.
Qed.
Local Ltac fp_cheap8 := first [ match goal with Hs : bv_unsigned _ = (bv_unsigned _ + _)%Z |- _ => clear -Hs end | clear ]; Stdlib.micromega.Lia.lia.   (* [comment removed for export] *)
Local Ltac fp_find8c := first [ apply Exists_cons_hd; cbn [fst snd]; split; fp_cheap8 | apply Exists_cons_tl; fp_find8c ].
Local Ltac fp_find8 := first [ apply Exists_cons_hd; cbn [fst snd]; split; lia | apply Exists_cons_tl; fp_find8 ].
(* [comment removed for export] *)
Local Ltac fp_find8s X tac := first [ lazymatch goal with |- Exists _ ((?lo', _) :: _) => let Y := leftmost lo' in constr_eq X Y end; apply Exists_cons_hd; cbn [fst snd]; split; tac
                                    | apply Exists_cons_tl; fp_find8s X tac ].
Local Ltac fp_piece8 :=
  first [ lazymatch goal with |- (_ <= ?lo)%Z \/ _ => let X := leftmost lo in right; first [ fp_find8s X ltac:(fp_cheap8) | fp_find8s X ltac:(lia) ] end
        | left; fp_cheap8 | right; fp_find8c | right; fp_find8 ].
Local Ltac fp_cover8 := apply sub_fp_cover8; repeat (apply Forall_cons; [ cbn [fst snd]; fp_piece8 | ]); apply Forall_nil.
(* [comment removed for export] *)
Local Ltac transport_after_call segs m m' MU WM ::=
  repeat match goal with E : shad _ = _ |- _ => rewrite E in MU end;   (* [comment removed for export] *)
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ (* [comment removed for export] *)
              lazymatch W with context [(Z.sub (bv_unsigned ?s0) (Zpos _), bv_unsigned ?s0)] => assert_succeeds (assert (bv_unsigned s0 = hiq) by fp_cheap8) end; clear H
            | apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ first [ fp_cover8 | unfold sub_fp; cbn [outside]; first [ match goal with Hs : bv_unsigned _ = bv_unsigned _ + _ |- _ => clear -Hs; intros; lia end | clear; intros; lia | intros; slia ] ] | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.
(* [comment removed for export] *)
(* [comment removed for export] *)
Local Ltac dlia := repeat match goal with |- _ /\ _ => split end; first [exact I | lia].
Local Ltac band_lin :=      (* [comment removed for export] *)
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
(* [comment removed for export] *)
Local Lemma ablk_int : forall lo hi, ablk lo hi ->
  exists k, 0 <= k <= 1 /\ 6807552 <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof. intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma sclr_int : forall a n, sclr a n -> 0 <= a -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof. intros a n H G1 G2. unfold sclr, KLS in H. destruct H; [exists 0 | exists 1]; lia. Qed.
Local Lemma iclr_int : forall a n, iclr a n -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ 4096 <= a /\ a + n <= 65536 + k * 18446744073709551616 /\ 6807552 * k <= a.
Proof. intros a n H G2. unfold iclr, AIMG_LO, AIMG_HI in H. destruct H as [? [?|?]]; [exists 0 | exists 1]; lia. Qed.
(* [comment removed for export] *)
Local Lemma ablk_shad_int : forall a ms, ablk a (a + ms) -> a mod 8 = 0 -> 0 <= ms ->
  exists k, 0 <= k <= 1 /\ a + ms <= shad a + k * 18446744073709551616 /\ shad a + ms / 8 + 8 <= a + (1 - k) * 18446744073709551616
            /\ 2148301824 <= shad a /\ shad a + ms / 8 <= 17594333495296.
Proof.
  intros a ms H A8 M0. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. rewrite !Shadow.shad_div. unfold AsanEmbed.ASHOFF.
  destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; Z.div_mod_to_equations; lia.
Qed.
Lemma gaas_sec_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (a SB ms needed idx : Z),
  rw_cells asegs m 0xd5338 [C8 (Z_to_bv 64 SB)] ->                         (* [comment removed for export] *)
  rw_cells asegs m 0xd5358 [C8 (Z_to_bv 64 4096)] ->                       (* [comment removed for export] *)
  rw_cells asegs m a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 needed); C8 (Z_to_bv 64 idx)] ->   (* [comment removed for export] *)
  a mod 4096 = 0 -> ablk a (a + ms) -> a + ms <= ATOP -> 0 <= needed <= ms -> 8192 <= ms -> 0 <= SB -> SB + 137438953472 <= ATOP ->
  (a + ms <= SB \/ SB + 137438953472 <= a) ->
  rng_aimg RNG -> rng RNG a 32 ->
  evtF asegs RNG (fun ms' =>
      ms' = MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 ((needed + 4095) / 4096 * 4096)) s1
                    (Z_to_bv 64 4096) (Z_to_bv 64 (needed + 4095)) (Z_to_bv 64 needed) a3 a4 a5 a6 a7
                    (Z_to_bv 64 (a + 4096)) s3 s4 s5 (Z_to_bv 64 AINSTANCE) s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0x3d600) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (a + 4096)) s3 s4 s5 (Z_to_bv 64 AINSTANCE) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x3d570) fc None m (seg_rom asegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_F_aalloc2s ()) [] "#/3_p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000g001WS10g002:S11g002XS12Q!s%1g003=S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%vg003bQ!tn$4NS1;!te$!t]&<O1S1=Q1:O2S1>Q10Q11Q!td%?O1S1@!sf%53S1A!sD'5!sa%BO1pB1000S1Cg005US1DQ!s%-g0063S1Eg007WS1Ff5g009?S1G!v<-;!s%'!s5/!s2+!s+5!u,&HO1S1IO1!s$3S1JO1S1K!s<3Lg009]S1Mg00:=S1Ng00;`S1Og00=CS1PQ19f3O2O1S1Qg00=iS1RQ1NO1O3O4Q1EQ1Ff6Q!u16!s/%J!tW5SQ1MQ1NQ1OQ!t,$!sc1!s%+8!sV'T!s/'UO1S1VO2S1WO1S1XQ!tX+S1Y!t[+7f6!t/2f6O2O1!s;34!s;/Q!sD32!sD%!ua+!s$%4g00>IS1Z!x4%>cS1[f7Q1VO2g00?CS1\O3g00?ap,2rcf8g00AIS1]f8!tS$3g00AfS1^Q1]f9f7!s]$BBS1_!sV$O1!s7$CfS1`Q1^Q1\f7O2Q1^f7f8O2!s1$!vL'!v'$aO1S1bf9!s@&\f;!s0&]f<!vu:!s%Ya!wJ'c!x>3!s$?S1dO2Q!uS1DAS1e!tr&>f<O2f=!u&+=Q1dO2f>O2!sQ%[S1ff`!u?$cO1S1g!uJO;!zG1!s/%!|,$h!u0E!s$%S1iO3Q1ffaf@!tI$!~]$j!x5$F<!xQ%AQ1]fAf?O2S1kf8O4Q!x&$g00GhS1lfAO2Q!x<+!s3-k!v6/!uv%!s;$GQ!#5[$m!uy$ISS1n!ul'!~A&o!s6$!uU+<O1S1p!u%&2S1qO2!s$%!t8'lfB!tR/!s3-]fBf@O2S1r!t[7rQ1mO2Q!sw'g00J0S1sQ1Ffdg00KRS1tQ1ZQ1tf0g00LYS1ug00N9S1vfdfcfbfaf`f_f^!|b%g00OYS1wg00P6S1x!vW$!uB1!s%;!up&yO1S1z!wl5{O1S1|O2S1}!}B$!s'$O2f\Q1W!#3j&}O2!~9&AO2fXfWfVfUfT!sE']fD!s\'SfRfQ!u%+PSO2S1~fPfOfNfMfLfKfJfIfHOOfG!#4o?!zH2!#7S'!u7$S20!s,%!z56!s?%2O2S23fFg00R@S24Q1:O1S25fEg00RbS26Q1FO1O7O3i203ms'pB0120Q1uQ1v!wE/f]f\f[fZfY!un,fS!up,C!up'RfQfPQ1~!ua3fGOOfF!uc:!|v22Q!uI%S27!uB,8O1S29!uT+2S2:fEQ25fDQ!u=,4f0!zn&D!zn/E!zn/EfCO2S2;!zn62;!zn1!sh,F!sh/FfDO2S2<!sh7<!sh/Q!{Q%hQ!{L,!vy&hfgfffe!{J%!v4'wQ!{8%EQ!zH$2=!zH0`!zH,2=!zH+EO2!w`,!wV,H!s\'!wr$Q1~fT!zS%!zC,OOfKQ23fJQ25fI!vc-3!xs0!tv-!x{9!tC,G!tC'!{}&~!tA3fKOOfJQ2:fIQ25fH!x$6\fH!w1/IfGO2S2>!w17>!w11!sY'JfHO2S2?!sY7?!sY,!wb&l!wb5lfkfjfi!wj%!wb3I!wb&@!wb0d!wb-@!wb+IO2!vO,!vE,L!s\'!va$Q1~!|a/!vO%OOfOQ23fNQ25fM!wb<!tv-!wj9!tC,K!tC'!y?&~!tA3fOOOfNQ2:fMQ25fL!wb6]fLfJO2!#876]fMfKO2!v},fG!#B&%OfN!#AO2NO2O1S2A!s>3LO2S2BO1S2C!sA3K!#B]6J!#B?;TLS2Dg00TlS2EO1Q1CQ1DQ2D!sP$!s-+1`Q1Ef4f3f2g00UkS2FQ1Nf1f0!#Eo$!sE$5!sG%O4!s3&Q1]f3g00VHS2Gg00VhS2Hf2!#4C$f1O4O2!#I0%2I!t0/f1!si%4f3Q1]f2Q2GQ2Hf!#4|%f0O4O2!t>+Q!tX%2f1O3O4S2J!sy%Q2J!sy&6!sN%!sy%6f5Q1]f4!sy&3!sy&2!tZ,g00XO!tV'f0O5f1n20010!s#$12!s-%0i213cs2!yz$1i223cs1!s3$2i231A!s1$3i241m!s1$4i254segs!s4$5S2KQ2DQ!w7>2IpB1121!s+$2!s+$3!s+$4!s+$5S2Lf0Q1F!#9:$!x[1PO2S2MO1S2!yf'2A!xj/S2O!sY3M!y~%!sq'2C!sV1Qf1O6!vn%!tB'2O!#Iz'QQ1]fP!vq%Q2O!vr%Q2Q!wn%!s['Rf!#Im3Q!tD%R!s>3O!zl3S2S!t<+RQ1]fQ!t<'S!t<&!u^,!s/%P!{S04!#4q%s!#4q4sfrfqfpfofnfm!#4q2P!#4q%T!#4q/k!#4q,TO2Q2M!#3]+!#3M+S!sU'bfaf`!s>'!#Nx7!#P622UO2S2V!#974OOfVQ23fUQ25fT!#5C;!uH-!#7I0!#<52]fR!tt'af`f_Q2V!#@O4OOfUQ2:fTQ25fS!#5C2!wZ$Tf!#Pu2fS!xJ%W!wW'R!wW3!s_$UQ1]fT!x;&!sh2T!sh%X!s>3R!y41S2YO3!xt1!yg'2N!tC22KQ!|F'WQ1]fV!wW$6O1S2ZO2S2[!s_'W!t-/\Q2Y!{g1WQ2[Q2\!u=+WQ1]!s9$!zS%\!{i'Y!{i1XQ1]fWQ!t:%]!t:'!#S`-2^!sz+X!sz$]!sz'^!sz'\!{4+y!{45yfxfwfvfuftfs!{43V!{4&_!{40q!{4-_!#=#'VO2S2`!yV,!yH,Y!s_'!#>3$2V!#<>4OOf\Q23f[Q25fZ!ze<!ty-!zq9!tC,X!tC'!{'$Q2V!#=Y4OOf[Q2:fZQ25fY!ze8Z!u6%2Z!yA+1OQ2`!yd1a!wH+[!#=F%Z!sX%!zc8W!#4Y1!wk&aO4g00Z@S2b!#>?%!#BT&!#U}j!#N{:!sA/{!#3V&!#VFO!s$9!#@Y-S2d!uB$!s8'!uL~!uL&;Q!u:7S2eO1!s$QS2fO2O2S2gQ1DQ1Rg00[lS2h!#<i$2hO1g00\XS2iQ1Df!ub$jg00]6S2kQ1D!sE$]TS2lg00^8S2m!s;'^cS2ng00_BS2oQ2og00_bS2pg00`BS2q!#]Z$`mS2r!s1%aPS2s!tS$3O2S2tg00b3S2u!s9$!vn%h!u$%v!#]b%bVS2wQ!sf$!s+'tQ!sW%2ZO2O3S2x!s6&1m!s6%y!zF$c=S2zO7g00c]Q!u%&Q2pO2S2{g00d?f0f2g00e1S2|g00eKS2}g00ekS2~O2S30Q1ZQ!s9$fKf0f2O2Q2~O3dg00g7!t>$\!#B^%31i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#As$9!sr$Z!s+$]f0Q2vO2!};&0!#65$3!#G_$S33O!#AF$9f0f]O1i2:7__arith!s~$:i2;1H!s1$;!sx,[!sx/[!~g&m!v}&gVS34!sO%Q1]f\!sE,!s;$!~q$^f0!~`3Y!~`24i2<1z!uE$<f1!sp&vO2S35f0O6!so&]Q35!sp3X!sp3Q!#3D+!zn'Q!zi/Q2jQ!zU&Q2l!xH,nQ!zA$Q2pQ!z7$Q2xQ2wQ2xO4Q2zO7Q2{Q31!wg%!w[%!wR%!wJ332Q32!w--_O!s[%:!vv3]!vJ&!s0$!#5}6]O2S36O1S37!sA3[!#Ka31O1!z|$38eQ38g00h4Q1Fp+01@!#;83!s<$f~f}f|f{fzfy!#;;2\!#;;$39!#;;-S3:fw!#;>+39O2S3;!t_&\O2S3<!#:2+!#9|+_!se+=!#:G$Q2V!#B=4OOfbQ23faQ25f`!#;D;!u&-!#;P8!tF,^!tF+>!#;e$Q2V!#C[4OOS3?faQ2:f`Q25f_!tI,S3@Q1ug00i_S3AQ1=!#p]$jOS3B!s4$!#3v$<O1S3CO1S3Dg00k2S3E!sD-!#oi1!#p;4;!#f1$3F!#6k'3G!#6~33H!xL'IQ36g00keS3JQ1:Q!s+@g00lR!#_{$3Kg00m?S3LQ1:fbO2Q3KO4Q!s5%pO2S3M!s8/xO2S3N!sr'K!s<&j!s]&S3O!sP+!y>$P!tJ1!sV'm!sV+Q!s8&tO2S3R!sN3f!sN+SO4S3T!t'+~O2S3U!uU7!sa'n!sa+V!s8&vO2S3W!sN3h!sN+X!t++zO2S3Y!s~9k!sV+Z!s8&rO2S3[!sN3d!sN+\O4O4O4S3]Q25!w^=!s_'o!s_+^!s8&wO2S3_!sN3i!sN+`!u/+{O2S3a!s~9l!sV+b!s8&sO2S3c!sN3e!sN+d!u,%e!s?&}O2S3f!u1>Q3>!sb+g!s[&uO2S3h!t23g!sN+i!u2+yO2S3j!t#92V!sW+k!sU&qO2S3l!t#3c!sN+mO4S3n!wA%O5fa!~^'!#B:';Q!#fT+S3oO2S3p!~I6qQ1Mg00maS3r!|H%nAS3!vY$tg00n`S3u!tQ$!#J?'LO2S3vg00o@S3wQ!s%7g00o_S3x!tJ%yO1S3zO1S3{O1S3|O1S3}!sA%~O4S40Q1Rg010>S41O1O3S42Q2|Q1A!}x%43Q25O2Q34g011CS44g012KS45Q1t!sm$46g013R!uM'g015<Q1Fg016!#lu-4O1S47O2S48g016nS49g017ZS4:Q2~Q3IQ!#56/pO1S4;O1S4<Q!#51'3G!#4?$!sQ$1Q1hO1S4=Q1jQ3EQ!s/$O2O3S4>O5S4?g018FS4@Q!#6i-O5O3f_O3O2S4AQ46Q1ZQ46f0g018oS4BQ!uO&g01:7S4CQ1tQ1uQ!#70&Q3I!#9q%^O2S4D!}$=!s+%mQ3l!#58%jQ3ZO4S4EQ!{N,VQ3hQ3iO4S4F!zj'p+01@O2S4GQ3eO4S4H!~8C!#6B$S4IQ3NQ!#5{$PQ3TO4S4JQ!#4w?Q3=!{:'4KQ3WQ!#4V$!#4L'kQ3[Q3\O4S4L!#3o%4MO5fbQ3p!#;{3Q42!vv%N!#<,%4Q34!{<$1;>S4OQ2Vg01<gS4PQ4=Q4>O2S4QO2Q1:!wL%Q44Q45Q3rg01=OS4RQ1CO2S4SO1S4T!ws$AQ2DQ1BO1S4U!sU$TO1S4Vg01>8S4WQ1Ff`f0Q!{A%XQ4BQ4TQ4CQ4SQ3uQ!sx$Q4@!x=/g01?=S4YQ19g01?fS4Z!s1%@DS4[f0O1O4S4\!xWC\!vH$K!v\&bO4!w?-^!vx'S4]!xT/AO2S4^Q4JO4!xQC!y[%S4_!y^'Q3fQ!yJ$4G!xN?!#?~'`!#?~&4`!x`&Q3_Q!#8+$a!x]-cQ!#7@$!#50$S4afcg01ADS4bQ19Q2:Q48O3fb!|Y$faO4Q1MQ3tQ!#4V&f1!wC$Q1RQ!#3V&cO3O2Q2}Q!wn$AiS4dQ1F!wl%3g01C1S4e!x8&fg01D9S4g!s6&hn!#fM&20000S4ii2=1xi2>2bsn10112=00021112>01Q45Q4S!~/$Q3r!x^'6f1Q!~8,Q!~3+4RQ1>f1f4i2?1ci2@6c_regsi2A7c_f!s1%B4c_pci2C6c_fcsri2D!sM$svn0112?00015012@12A12B12C12D!t%+3!sKC:f1f2!sKC@f1f1!sKB43f1f0!sK>f0!}a,f!}`$i2E<access_valuei2F2m'n200112E00012112?12Fi2G6resulti2H4acc!wB&G!sK'E12HS4jQ4gQ!#8h,kQ4e!s6/li2I1r!sa%I00031!sj&0Q4NO3i2J1bpB012J!#3@$!z}+Q2UQ4Q!#uh$!#33-!~s'4UQ4VQ!~O>4afcQ3p!zv-S4mQ!zY&4i!y`7jQ4kQ4l!t|<!tw-AQ4UO1S4nQ3LQ4Ug01EAQ37O1O2Q4n!t~;f0!t}04m!#6?%!|9%Q!|4$Q3v!|5$Q4fQ!{s3!u'Wi2K1o!u0$K!w%&36!vq-!|36!#6%,f0Q!#8LC!v9/2|!s{83q!#8x'oO2Q4YQ19Q4Z!s+$[g01FdQ36O1O1O4g01HB!s4%6Q!#8,$_!v1&4g01Ie!s8%1L!#Q`%37!#aU,4pQ3xQ37Q3~Q3vfY!#@e&NO1Q3L!sU%O2S4qO2Q1Z!sA'g01KQQ!sb$O2Q4qO3eQ2|Q3sQ3~!sO%!s1$g01M5!xR%!sG%1:g01NWQ1]Q1LQ2GQ3xO1O2O1S4r!t/&:Q3vQ4rO3eO<O6!{C+g01P4S4sQ19Q2VO2S4t!{S&g01P^S4u!{e+6Q!#7,%Vg01RNS4vQ4=!vW$>O3O3g01S9S4wQ2V!#<P%3O!#@p%Q4AQ4oO3eg01Te!yp$@!t/$Uj!s3$!#QD7Q3BQ1?!$3P,!#a903H!#PA34xQ3EQ1?Q4x!#Bi$yQ4?Q47!wB'@O1S4z!wE$@Q4yO2S4{!v<%4zg01WQS4|Q1FQ2:O2Q4{O3dQ2|Q2}g01XSS4}O2S4~!#]x&1Y3S50Q4yO1Q4}!sR&1A!#?#$Z3S51Q1DO2S52O1S53Q3LQ52Q3uQ!s?$!tg%O4O2S54!tR%53g01Z_S55!s{%54O3dO>O6g01[PS56Q3tg01\1S57!#C,$1Q40!#;2&g01]US58!#XL%gQ1iQ1LQ3~Q1mfN!tj$!#`|$S59Q30g01_@S5:Q1^!sS$LO2S5;!$#a&L!sP&<!s4$gQ1iO2S5=O2S5>g01_[S5?!u~+`6S5@!sk'Q2~O3S5AQ5;!#|N%5;Q5A!#{y&1`SS5B!sS+30Q5AdO4Q!su'Q5@Q5<Q5=!sp+CQ5>!sp'>Q5C!s2'B!sN+30Q5C!#>u$:g01a3S5DQ41Q!vD+O2!vb$aTS5E!#[f9!#@S4!#GP2!#F/$;O2Q3iO4!#A1%e!#Ar:4I!sX':O2!#G<+!sH%!#Uo%Q3<O2Q3S!st$!#GO14!#Ay'WO2S5F!#GA'!#G0&!#\$A!sr&!#TE-eQ!#R@2!#R#%Q36!uL&Q3jQ!#Pg&S5GfaQ!#PF3!}K=!s5;!s//2!s/-;Q3CO1S5HO1S5!$LI,S5!$J{3!s$3S5K!~G&5K!~G$5Lg01c>S5Mg01cj!#O30;Q14!s\%NO1S5O!#O8+!t8$!#O8&=Q3D!sA-I!#OS0IO1S5P!#n~0y!t^,QQ3EQ5PQ5Q!t^%RO4S5SQ47Q1uQ!vh$2}!#7K$d\S5TQ19Q3>Q36O3S5U!#Tn5!vQ0;Q27O1S5VO1S5WO1S5X!v+1YO2S5Z!sm4!sa%8O1S5[!sS,\O2S5]!#FX15^!#Uv3Q2|Q!#6''5!~~$_!#6'&Q!#5~$3pO2Q5_O3dQ!#5n&Q50Q5L!#5i-!#5Q4!v7$!#5Q$`!#5Q&Q55!s^%5`O3dg01eIS5a!{q$B!#>J&!|$%!#QG,!#Po4!|F+4DO2!|C6f0!|B52i2L1y!|G$L!wm%Q5U!#;1%3pQ4vQ5!vw$5RO3O3!s?-8O3!ve-101Q5^g01g1S5bQ5UQ3oQ5YQ5\Q47!y2$R!#7+%!wv%c!s4'\O2O9O4g01h]S5dQ5UQ2}!#9o$f0O2S5e!vy'!yN%=Q4DO3f0O3!t|$!sA-!#N-'aQ1VO2S5fO2S5g!#V2%`O2S5h!s`&1s!#5`%D!#5`C!s+0iQ3h!#O#%fQ3^!#P_-BO2S5i!sU1K!#QO&S5j!#O{5|O2S5kO2O2Q3Z!#5^$!st'DO2S5l!tQ7KQ3c!sz&mQ3aQ3Q!#Q?-4I!#Pi&O4S5n!#R;DR!sr&o!tn1wQ1xQ5k!#l{-O2Q3VO4Q4^!t:'_!sZ&5h!#84%!u8/CO2S5p!tD:!v%1c!wv&!$Am$!v}$5F!#Tw2k!#Tw&!{3&fQ23feQ25fd!#mR8!ul<!s+%S!ur'Q3P!uO6N!uG'!u:25j!#Vc-4]!sJ$!w&+5nQ!xr3!uj:b!uj&r!uj,!sH-faO2S5s!y/&!#:Y,k!#]K&!u|&e!}i%f1Q5ZQ!#5-2fdQ25fc!$'j-i2M2K0pB112Mf1!|M04!$6;%f_!#7k$tQ2!#Uz$i9S5uQ1DQ!#GM$5gO2S5v!#uU%2}g01iUS5wf0!sG'sO2S5xO2S5y!sj$!#x3%0Q5fg01j2S5z!s1%kcS5{Q5f!#wg/p-0!t&$!s%%MQ2hg01mHS5|g01n4S5}Q1Dg01n]S5~Q1DQ3{O2S60Q!s?$Q!s:&yO2S61!s:1w!#J6%S62!s9'xO2S63O3S64O3S65O3S66g01oFS67O2!#y@&O3!$%,+202S68Q1DQ!s+%!$%9$3O2S69f3g020PS6:Q1DO1O4f1!sF&2O2S6;O4!#z#&g020nS6<!#z+6g021RS6=!sB:26S6>!sB7f5O6S6?!#{&A!$&'$4O2S6@g022ZS6A!$%U&fO2S6B!#{E%O7S6CQ24Q2oO1Q!ty9!t:B!$&C$\O2S6DQ6AQ2t!t&&S6E!t$gbO2!s}$!uJ%!$YJ%2S6F!t5+G!t5a!$+m&6FO3Q6AQ6@!#~Z'!s}'=!s}U!v'&!$,r0!~n$6HO3S6I!t3+!sl@Ig023AS6Jg023h!v5-oO2Q19O3S6K!x:-LO8!s$%!$$f@i2N4__x!$HB$Ni2O4__x!}z%Oi2P4__p!$,\$PS6M!}c1`f3Q1^f2!y_$O!$f=&!$NS&bf3!s0&]f3f4O2f5O!$Ww+Q1]f4!u{&NO2g024KS6OQ6NQ1nQ!$aV%8O1S6PO2S6QO!|`$R!#M#$!s+8129!s+$N!s+$O!s+$PS6Sf0Q2d!$6T+fafcf1fJfWfYO8!$'?-!t1%T!#Tu$2}Q5wQ5f!#5;&h!sD%UQ2~O3Q!#5w$5xQ!#5l&!sS$qf0O2S6V!#5\/faQ5zfaQ5{fa!#5O:MQ2hQ5|!#4m0zO2S6W!s:&61Q63O3O3Q!#4V0S6X!$-u'!#4T%!#4:$f!s6+;f2!s;'O4O4S6Y!$/D'!|2:!{J:!#4494O6!#41G<O2S6Z!|d$!#3y&S6[O7S6\!}ki!{t&dO2S6]O3S6^!t;$Z!t;+_!t6C!#4T-=!sH<!t[@tQ6JQ!}>-!}9G!}1%!|s%!y+-`f2Q1^f1!#7N%`O2S6a!|_&1!$m|$!zR$b!}/&!s3$c!$ai+3O2S6dQ6Of3Q!|O%!|FFP!|=3cf1fVfWO6!|95e!|90rfaO2S6f!|0%!u:'!sG+f1!|+%g!sF%6Of2f1!$WQ'6hQ6O!sI%!sX,!sG$S6i!#Xk$6j!#X\%6j!uJ$f!uG+g024g!sc%!$VU8!vy$4i2Q1n!s1$QS6k!tp&6h!$UV,QS6lf0Q1]fd!#4I%mfcf!|u$nQ6OQ6mfcO2Q56Q3t!#Yh%GO1Q!#~w2SO2S6o!#up$6pQ1RQ3tO1S6qQ!#]H$G!#]H&S!#]H%UQ59Q30Q!#]8+!si$r!#]8&S!#]8$6sQ5=O2S6t!#\1/!sV&!vD&uQ6r!vG'rQ6u!#\1+!sN'30Q6u!#\v2!t&&!sk&vQ6t!sk'tQ6v!sk,!sN'30Q6v!$,/$6wO:Q5D!v20!#\t$25GS6x!vK1!#tr$6pQ6qO3S6yO3Q!#]?'H!#N]PZQ3j!#J^%iQ5mO4S6z!#KX+FO2S6{!#Hf3W!#Lp$6|!#Hq2d!#N`$6}!#Hq$^!#LN0HO2S6~!#Ib9_!sz%70Q4GQ4_O4Q!#O3'5o!#Nt&O4S71!#N`DN!sr&2!#N`56}!#N`15j!tr/EO2S73!sx4!#Qy$S7!#K90d!#OI'!si/GO2S75!ti:!vN1g!|1%76O2S77!#LD%S78Q5FQ4I!#Ma/k!#M[&S79O4S7:O4O4fjQ23fiQ25fh!#O94S7;!vE=!s+%O!vK'Q4^!v$$S7<Q!uv+7!#OP'S7=O4Q!uL26|Q3U!tv25m!tv'O4S7>O4S7?!wu,71Q!ye3!v8:f!v8&@O2S7A!v8+B!wF0eO2O2S7C!#VV$!#PU+k!$-='7D!tW%EO4S7FfiQ5ZfhQ25fg!#mKI!#_;-1!#c;1!#_\-!%,|&7G!s,%!#n&47!%0\3S7J!#bt%7JO2O3S7KQ49Q!$3$%!#b@37!#b@%S7L!sD&!$33-7H!#b^+4=Q6P!$3'%6P!sZ%MO5S7N!#b?%!wT&!w`@7BQ5F!vx+!vg'OO4S7P!$Yl+!$xS35XO1S7QO1S7R!ua+2S7S!w>2O7S7T!#ai/7KO2S7U!#ai15ZO2Q7UO3dS7V!#al/7K!#al&S7W!#ao8!ug$O4O2S7X!#ao-!sa$7X!sa$Yg025hS7ZQ1F!tk'fg!#th'Q!#tc'7MO3O3S7[Q3~Q4UQ4\!|u$>S7!%#F$:Q4B!$10;7Lf0!{_66z!w=,6|!#^a&S7]O4Q6~Q!#5C<72!}h,^Q73Q7=O4S7_!}Z378!|@0fO2S7`O2S7a!}o+79!xI%bO4O5fj!up&5ZQ48O3S7cfiQ25O5S7dfh!$nL$012=!#e=%7TO2S7eg027WS7fQ1FfgQ1SQ1YQ3xQ1WQ7[f`!#zi41X!}q%gg029FS7hQ7[!s]$]Q1S!#z,+g02;3S7i!u@$!$u_+Q4t!{>%2!s9,2U!s9'!#yG'7MO3Q!#z,$!sA$6S7jg02;QQ1SQ3x!#u9&\O2S7kO3O5S7lO:g02=7S7mQ7eO1O;g02>^S7n!#<m%HO1!xz$[Q1:g02@MS7oQ7dO1i2R1v!v9$Rg02A5S7p!#<}$7[Q6oQ3~Q7j!$Sl$:Q5d!sO%S7qO6!#=Q-7;Q!|k$!|<4!#4T9!#497!#4l={!#4'-r!#4>4s!s95t!#4Q&t!#3N$ug02B^S7vg02CJS7w!#pJ,pO1S7x!#4B,s!#p=;!tL$!#4]+1|!$@b&|!t5%yO4S7z!#4]/!{=0!#:D1!#93-|O2S7{O2S7|!#=2&75Q7>!|Y%7OO4!#4m5;Q!#4]0}!#4]3!#4Z0uO2S7~!#4Z17SO2Q7~O3dS80!#4Z0u!#4Z'81!#4Z9z!#4Z&82!#4Z/uO1Q82!sa$3g02D6S8!$34$!#oQ3!#3`>LQ1:f0O2S85!#3j$86!#3j+S87!#8Y,_!vN$:O4S88O4fjQ7}!#?J42i2S1t!{-$Sg02E^S89Q7wQ1W!#60,yO3O3S8:Q7{Q!}|%8!$5<,!#Um$1WO2S8;g02FFS8<!#]#%!~9/1VQ!s>-g02FdS8=!t8$=!t2$Q4u!sK16S8>O5Q5d!$Bq&2HOS8?!tU$AO2S8@!v_$Z!v2$!t7%g02J7S8AQ1|Q76O2O2S8B!$5M/DQ7@Q!#WS$!z'+!sV$f0!sU%CQ!sX+<!$02$!sL/Q7@!sM%DO2!uq&!tZ%EQ5zQ7@Q5{Q7@!#fVA!#X0+!#f<'6WQ64!#W}5!#Wz2!#Wp&3Q69O4f1!#Ww+!#WrC!#cY`6IQ6J!#Wh&HO2S8F!#aH3!#VJD!#W|[8FQ6]O3S8G!#bl9!#`sI!#V`,O!#Vf$S8H!#`[46`O2Q6O!#V_%VO2S8If3O2Q6c!#Vv%5!#YV$8Jf4O2Q!#_vU8Kf0Q2dfg!#Va,hf1f3fOfZ!#_v4!#V`$!zK28E!|r$8DO3e!sE3!z[&{O2S8L!sP78@!s5&8!|E$US8M!|i&3S8Ng02KAS8O!||'!tN+8NQ8DQ1:e!#Qf-I!#QfPbQ3Y!#Qf%pQ5oO4S8P!#A&+70!#Jf2e!#8^$8!$B+$4I!#Ni0IO2S8RQ7_!#PbD!#S+$S8SQ!#Pb48Q!#Pb2mO4!#6}/!#Kj%!#6p$!t/9!u-1h!yR&TO2S8U!#Ln&8VQ5F!#R|13k!#R|&S8WO4S8XO4O4fkQ23fjQ25fi!#P$58Y!tT6!#9%17|!u&-!#8t$ZQ25Q!#8c:!#@2<;!#?u0!#M`-;!#@J25N!#?d,8[!#?w38\!s95]!#@2%8]O2O3S8^g02LkS8_Q8M!#@,,hO1S8`!#?j+!sq$!#@,+!#@H-!tG$!sA,!$1z'5OO2O3O4S8a!#@&/!v8%!vk/!#Hd$!s2&!#@0&8B!#V-+!#<R%O4S8bfj!#Mf6;Q7QO1S8!$yV'S8dO2S8e!#<|3!#@&/8^O2S8f!#@&2}O2Q8fO3dS8g!#@&/8^!#@&+h!#@&8!ud$!#@&$i!#@&-!sa$8i!sa$jQ!#?}F!}d27|!}J'!}=&S8k!}@98S!#]8'8lQ6{Q!#@N&!{V+8e!{V5!#Ks$SQ89Q!#4R%7O3Q8Bf0!#>]$!#45,8YQ!wO$!v}4!$9xH!#HP:!#VS?3CO1S8m!xJ%n!xU,o!{D/pO1!s$AS8q!{g'q!{g%rQ5Mg02MWS8s!{%&!{_0p!{D01\!sA-o!sA,!$9u/!u>$!tr,O1S8t!$9z%8!#J9$8uO4S8v!{~&!vj$!$9z%2NIS8wg02NgS8xQ19Q8B!{W'\O2S8yO3O1S8z!#He5!ve0!w$/;Q!%RY$O1S8{!v59|O2S8}!s{6!|a/~O2S90!$:=191!|rBrO2S92!|r28eO2Q92O3dS93!|r1r!|r+94!|r:v!|r'95!|r0rO1Q95!sa$6Q!$:A7!|B5!|1%!#7q'!#9S-!#>>%TO2O2S97!#e~+!|Z-f0!|Y;!$:O&8wQ!x8'g02OTS98O3O1!#V;%8e!$:d+8uO3O3S99!sB-8O3S9:!$:j191Q5bQ8zQ8dQ8|Q8~!$:e%8u!#TX%!x>$9;!s4'!x#$<O9O4Q5dQ8z!w1$!$:Y&!tn+97Q!yu%!$:^0!sF+!v3/1]fj!#<f$9=!#A'$!s`,!$:^'M!#@?O4IQ3U!#@?$75Q72O4S9>!#?g+KO2S9?!s^1KQ3a!#>,$9@!#>U2i!#@]$9A!#?M$o!#@]0MO2S9B!tZ7KQ3P!sz&CQ73Q6|O4S9DQ8R!#6]+!#\>%O4S9E!#AFDf!su&F!#AF59A!#AF170!tu/JO2S9G!sx4!#C^$S9H!sx/fi!#B/'!si/LO2S9I!ti:!vQ1l!x@&!tD$K!#B$&9LQ5FQ7!#Bp0k!#n:&S9MO4S9N!{t$oQ23fnQ25fm!#B$59O!#F4E^!vN'Q6{!v'%!uv+9HQ7|!uV'!uI29@Q5l!ts272!ts'!wq%P!wo3!xD2!~Y51]f!$?L$S9!$+A$9R!#om%O4Q!zK3!vs79QO2S9S!$>w,5o!#m4/k!#m-&O4S9T!s,%UfnQ!$<#&8}Q!#6p4VfmQ25fl!$<&0T2K!%P2$T!$<&'!}q;i!uK&W!}q-S9X!#{r$7kQ!%22%\!#LN%8yO2S9YO3S9ZdS9[Q9Z!#U=%9Y!sO$!t;&g02P9S9!s]'!tC/!yj%]!vc%^f0O2O1!$-7-1Q1\!#a&$!u/'!sm+!w:$1\!sX+!$/5%9^!tI/Q9\f0!sL/!s~%S9_f0Q9]Q5zQ9]g02PVS9`!t_%Q5{Q1|!%6]1!%6Z1!#UO%!#UM+!$6N\!$+]$|O2S9a!$6@G9a!$'c1!#S{:!$4T,|!#SX%|!$&a%f0!#RA0S9bQ5?!sT&9J!sT%9J!sT$Q5{Q9J!v-18HQ!#SI&m!#SI,nf1f9fUf`!#SI2S9cO3O4!#R$&!x8+9]!x01?!sD0!zV+m!zV&d!x`&S9e!sY'!sV%!sS/n!sS&f!sS+gQ4}O3!#~|%!sW&e!s:$S9h!t@-g!y:+!$'V%R>S9iQ9eO1f0O4Q9hQ!$,#19\!$+\%4}O3g02R_S9j!|5%!%\d%!&#f&9kQ!s@+!%^X$1!sj,2f1!sj&S9l!tv&9l!sW,3f2!sq,g02S8!$,>CL!s+$=S9m!u&&9k!~c$L!s+$=S9nf0!vR,o!vR&oO2S9p!%C8%!tN+Q!s9$O3O1g02SYS9q!#=b+R!#=bO7!#S|$K!#7O$9FO4S9r!#:2+PO2S9s!#6724^!#9g%t!#:72n!|G&uO2S9vO2Q8S!#;'0RO2S9w!#7685i!s}&xQ9GQ9@O4S9y!sa,NO2S9z!#7k3!#?p$S9{!#9~&O4S9|O4S9}!#>-A5p!sa&~!#>-6u!#>-19C!u>/OO2S:0!v74G!sx%:1!#>-/nO2S:2O2!#Ab$:3!so/QO2S:4!to9!v{2q!y&%:5O2S:6!#>4&:7Q5FQ9HO4Q!#A^+k!#AG':8O4S:9O4O4ftQ23fsQ25fr!#>45::!yEE5o!vT'Q9?!v1$S:;Q!v#+:1Q7|!u\$O4Q!uL29tQ8R!tv$S:<!ty,9F!ty'O4S:=O4S:>!#>=3yQ!xg+9{!#>=8p!v;&?!#B},O4Q!z{3!vy7!sZ%!vl&@Q5F!zt$!#@G,k!#@A&S:AO4S:B!vl$sQ8}frQ25fq!#=v-f0!#<a%1[Q:?!$EL%8`O2S:CO!%Kc$ZQ1D!#;K$!#;D&:Dg02T8S:E!sZ$VO2!~J,1V!sP$S:FO1S:G!s<&:5Q1]!zj$VQ1x!s5$!zh$!tE$!s3'!#68,TYS:H!s@'Q6OQ1\!vP&I!#:5,[Q1]fr!s?&J!s-&K!sW%:!%py&!sz+U@S:LQ!sN&!sz$!ty$2S:MQ1`!s7'!sz$s!sr&N!s-&OO2Q1^Q:O!#9e$!sz-gS:PQ!sN&Q:F!u{'xQ1]ft!sd&!#bz&\!uW-VMS:RQ!sA'!s_,!tM$!~'%S:!%fe$Q:S!#9t+xQ!s<'!sT+v!sT&!%go&DQ:Efw!sa&!wG&fx!wF/fx!v:&Q1[!s2+!t2+:H!s:&Q!w31fy!t7&U!w$&U!s`&!s^'L!sH&Q!vo1fz!s^&V!vd&V!vd0Q:P!sH&!v^/f{!vS3Q:R!s;'!vM-f|!s9$f|!vA-!s:&!sG&}!s3,!s%2!$Y]$2W3S:!$K$%g02W_S:X!s1%XHQ1D!#u&+S:Y!$K\&|O2S:ZO3!#r_+!$Kg'!sc$Q:YQ62O3S:[!%ue$Q!t0'!sh'}O2S:\!s:&!sZ,W!sz,1!sh$!sc$5|Q64Q67!#33%!#sg@!$Yq$4O2!$L`-S:]!$Lz'!sG%5O2S:^f3!$M+-!#t5C!$ZX:Xi!#F>UHQ2wQ6D!#E^&6S:!$Ka+!s`AFQ!%]B&g02YMS:`!sw&6ZO3!#u>&2!w}+a!%X>$zO7O8!#uGC<!#HXXJQ6HO!$XtH!$MTIH!$MT,!u+Z!voK!#wM$6FQ6HO3S:b!v}+Q!vx,@O3Q2t!vhN!t@@:a!xk0!tuJt!yH1!#y'Si2U4__x4!s4$Ui2V4__x5!s4$VS:cQ!#3#1:Fg02Z0S:d!#HS%:e!#Gw&!#6L'f5!$Q7$!#4T+IQ1`Q6cQ6Of2!#5w1!se&Q!#yy$VO2!sm,6O2f3!sm-!t6%4!#<:%fQ:f!s?%!s+8!#zC6U!s+$VS:gf0f2f9p+01@f1f8f7f=f>fwO9!#Mz$i2W2r!#O6$Wi2X2q!s2%Xi2Y2H!#NF$Yi2Z2H!vu%Zi2[2H!w/%[i2\2H5!s2$\i2]2H4!s2$]!s+$Ii2^1q!s1$^i2_2H3!s2$_i2`2H2!s2$`i2a2H!x&%ai2b2H!tK%b!s+$;Q8Ag02ZMS:hQ:CQ1G!~1+iQ:?O2g02ZjS:jQ:?Q8`!#SyP!#SbK8`O2!ze+!#S0:^Q1\!sP$!#Rx0S:kO3O6O1O!uf%T!s=%!s2-T!s>1012T!#O>&XQ4}O3!%;<%8?Q1W!#~P$:lQ1!$/a+8yO!%:],1:Q8yO!%7d&!#EK'8;Q8LO!#Z3&!$#'&:l!s5&!#qR$!t-%3S:mQ8O!t<'O6S:n!sV'mQ8y!#~|$S:o!#qp+MQ9OQ9UfnQ90!#\11!#z0Z!#mz,4;O1S:!#q9%S:q!#m{3:!$;M4:s!#qE%:sO2O3S:tQ!#z%-!#q@-:r!$;$;!t:$!se$u!#z?27!%8|$:vO4S:w!#z#/!#aFI8yO2S:x!#a+,!#`6%:y!%eu+!%uQ7;Q5V!u\%zO1S:{O1S:|!uq,}O2S:~!#`Y3!#pK/:tO2S;!$\U%!#pK'90O2Q;0O3dS;1!#pK/:t!#pK';2!#pK8!u|$O4O2S;3O!#pK,!sa$;3!sa$4!#z?G9>!#d2+9@Q7|!#k+&9BQ9EO4S;5!#S189F!#S[&S;6!#f^/85!#f^,!#g{':~!#g{4!#zM&!{R$!#zB3!{P$!wg$!w$4!#zBw5IO1S;!&Ge+;8!{K-;9O1!s$AS;:!{n&;:!zn$;;Q5MQ!#z07!st$!#z08!tD$!#z0;!tm,O1S;<!#z0%;<!t?%=O4S;>!|/&!vX$!#tl2y!#gO&;?!{]4!v55;Q!#ya9;@O2S;A!si6!|'-;BO2S;C!#io1;D!|<A;;O2S;E!|<2:~O2Q;E!{?$F!|<0;;!|<,G!|<9!v1$!|<%H!|</!sa$;H!sa$I!#ya8!{d5!{S2:x!{S4S;Jfof0!{U;!#yI4yQ!#yD/:~!#yD+;=!%5&,:~!%5&5S;KQ;DQ5bQ;?Q:}Q;@Q;B!#yA%;=!#y3%;@O2!s1'BO2O9S;L!#y>$!vi+4}Q;?O3S;MdS;NQ;MQ5u!s>&2}!#ay+O!#ayO5j!#aG&!#[#';O!#[#/!#]^1k!#a[$;!$QQ$!#[A$Q!#_319{!#yR';Q!#4l/!$;&%O4S;R!#wy:!#_f0!#``%;P!#DP%!#``&!#[+09C!#`B/kO2O2S;SQ74!xh%z!uw7!#sK1!$zN$!#sH&!#uk03k!$1c&O4S;TO4O4fqQ23fpQ25fo!#_w5;U!#|zE_!#bS&Q6~!uH$S;V!uK07|!u94!{E2!te-WO4S;X!{u4!wH1:x!#96,!v3EdO2S;Y!v6-6|!yA%!v6+!#}<+;Z!s,%[fp!|P%f0Q;AQ!#3g4\foQ25fn!#_`-!#C;%!$LM&\WS;]Q9K!$Md$;^Q1!$LM1Q:hQ9!$qH%;_O2S;`O!$LK09JQ1!$LK0:hf0!yX&S;aQ!sX+!$LK0:h!sa$!sM&b!$LK'9KO2S;cQ5zQ9JQ9c!$E_3:hQ;!%9~$O2Q;b!$E_2!sE%8;!sE4;^!s5&89g02^?S;d!up&3S;eg02^kS;f!v''!tC+;eQ;b!$ET2OQ;UQ!wH$;C!w+2!#ESQ!#9]0!s//7GO1S;g!#9d-!&g`3S;i!s95j!#<m&!%rF$;kQ8_Q;d!#<m6i!$@=81GQ!t:$!#Ex8!tb$!t$$lO4S;m!#E_/!|$D!{^%;`!$-F+9BQ!{:%fp!#EY6;Q:{O1S;!$9:+2S;o!{B4!#<'0kO2S;p!#<'1;CO2Q;pO3dS;q!#<'0k!#<'+r!#<'9m!#<''s!#<'/kO1Q;s!sa$t!#EAG!#8H17|!#8-,!#7V?!#4l'u!#4l/85!#4l,!#64';o!#644!$@e,;dQ;Y!{c$Q;`!#EI%g02`US;!%>o$!|^&O1S;wQ;wfmQ;_!#<%%1:!#V-%;wO2S;x!&7<ltQ2wg02a2S;yQ!$UZ%H!#[E'!#Yj@S;z!#48&Df0Q:hQ1]!#47%S;!#fB$O!&7`%S;|f0fo!&7c0O8!#3N-fmO2S;}Q;`!$''%:Q:!%ju$!#>@&Q!#>@C!#rU1!#=y1m!#=y%~O2S<0!#uP%!#rr$:=O4S<1!#K79x!#=O6~!#=O19@!#:l-!#rp';}!#rV%S<2!#rY$!#q`'23!#q`4!#<U&<3!#@rEm!#z<&!#z9&!tN07|!#sv3!{-2!#sG%O4O4S<!{l4!#ug185!#AL9!s+&!#<O1o!#?\0!ur$!$4a'k!#Ag,<5!v,$rQ;ofqQ25fp!#<,5!%,\-P!%,\5]fn!&B{$<6O2!%,c$<7Q!%,['PfnQ1jQ<6!%,Z%]!%,Z%!|UN!$12V2tQ6A!&A&-!sS@y!%A/6jO2!#ec+!}FC<8!sZ$`Q1^f0Q32!#q?$33!}N&j!zh%!}H&<9f0fp!}H2!%-Z0PO1O2O6Q!%-U-P!%-U'!w#$!#nw$!#=<&QQ<!$SQ&!yfD!#FV-oO2S<:O2S<;!y{-!y0=!#T4<!#=t1;!s/1!s>'!&>^&S<<!#=d3<=!s95>!#=w%<>O2O3S<?!$~=2!#=z-!sg$!sM$@!sD7<!#=}+4=Q2ZQ!$p^$!&MU%<AO5S<B!#=x/!viPlO2S<C!#L1/!vf+!#>&2;Q!#=z/<D!}74S<E!#=}/<?O2S<F!#=}2oO2Q<FO3dS<G!#=}/<?!#=}'<H!#=}8!uc$O4O2S<I!#=}-!sa$<I!sa$JQ!$~40p!#QN%<:!$o&+<AO3S<KO3S<LQ3~Q7\Q<CQ!$~'@<@!$~''!$'gNfpO2O2S<M!#6_,!#7|$O5fs!tj&;o!$MU$<Nfr!$}-$<Ofq!$}-3<EO2S<PQ!$}%$p!$5}$!#4y$!&h{,<CO1S<!&cG,Q3xQ<CQ<Lf!wg$!$}K0<RO2O2Q7hQ<LQ<QQ1]Q<Q!$}C+!$r@%<L!#6<'!#J$%<:O2!zG%!$r3&<QO2S<SQ4w!w2$=!w+$Q4u!tr&O6S<Tg02aUS<U!s:$!{7$!$}H&!u=%VO5O5O:Q7mQ<PO1O;Q!$};'Q!$};$<!vy$7oQ<OO!%MV$RQ!$}+$Q!u8$SQ3~Q<Tf0O6Q7qO6!#Md'c;S<WQ<C!#jP$<XQ!#Md,<0!#MN&S<Y!&'>1fl!#jG%S<ZQ!sD71|!sD%[Q<!%}6$:Q<[O2Q<Zg02dcS<\Q1|fl!#K|$!vc2CO2!t++]Q4u!t;'!#LN&<]Q<[!#M<+<X!s5&!$w=$!uC%3S<^g02fUS<_!uV'!sg,^Q<[!#M72RQ::!{1B!#?g-S<`O4fsQ<D!#?j1!#MdB!#ca:!#JY'!#l1&<a!#6F4b!s95c!#6Y&c!#5V$dQ8_Q!%$;'!$fi-!sd$!#M7+!#6S/a!sA&:vO4S<e!#6=01Q25Q!uf&!#L]5!u,%zO1S<fO1S<!#Og+2S<h!#C%3!#5f0dO2S<i!#5f1<DO2Q<iO3dS<j!#5f0d!#5f+k!#5f9e!#5f'l!#5f/dO1Q<l!sa$m!#k$Hr!#D$+9tQ85!$@G&9wQ9|!#Le:9~!$;L'<nQ:0Q:3!#GJ%9O4S<oO4ftQ<h!$<a4!#LZ,7wQ;}!{-$Q<0!#j}&!|s%;]Q98Q1WO!&5I&!#XI,8<Q1U!w>%p!#XC/:!#t@$!{f&;]f0!sh%!sM-!}[&p!#ul1:hQ9Y!#WC&<p!#WC,]!sz$!sl'eQ98g02h?S<qO6!#Nn%!tw%3S<rQ;f!u,'O6S<s!}@'rQ<p!#v%%<t!}C,S!#c2O6|Q73!#I>%BQ9{O4S<u!$?P+!#KE2]fo!#L7$<vO2S<wO2Q9H!xF$!sM$!tN$O2S<x!{f'n!$@Z0!#cH$O4S<yO4S<zQ!$E#A!&C&%<{!#Lt5<v!#Lt+S<!tc$}O2Q9F!#K<-9tQ<;!#SO$<~!z=%!t88!t,/:JO2S=0!$@P&=1Q5F!#LQ13k!#rf'=2O4S=3O4O4fuQ23ftQ25fs!#Mn5=!vt+}!~t$!{5:!#\BH!#5\:!s%'!#\:/=5!#5S3=6!s957!#5f%=7O2O3S=8!#\:/1m!#5K+!sd$!#r%8!t:$2O3Q;lO4S=9!#zX0}!~W<!wH%<pO2S=:!$J;$!~_2!vM$!#Dv4!#63/=;!~{4!#63/=8O2S=<!#632hO2Q=<O3dS==!#63/=8!#63'=>!#638!uY$O4O2S=?!#63-!sa$=?!sa$@!#63;!{j;<{Q85!{3+!zz'!y~+=;!y~5!#5[&!~x$!#5P08?Q9v!v{&AQ!#5S4A!|\$G!yg?!s%,;!s%u!&txT!s$ES=BO2S=CO2S=D!#i>2uQ!#i>18Af0Q=BO2O2S=EQ!sX+!%6c39u!sM+F!#i>+vO2S=GQ5zQ9uQ5{Q9u!%6c=!%6f3:ZQ66O3S=H!%6^G9f4Q!%ty-:]!$AOE!%gRO6O6Q6[O7!%7:`DQ6AQ6!%7/K!$?r\!%6q,!u&b!$?N+@!%s`%Z!$AjI!$7TF!#YW&9aO3S=!%sUH=I!%hx5S=J!%9CUU!s+$PS=K!zN4`f4Q1^f3!%i:$=L!%9B%`!%9H$f2f4!#NX$^Q1]f4f5O2f6O!%s+3|O2S=M!$N:$=M!%iC>!$>TBPS=N!%iX2qfsfpf1fZfhfi!$>Z&!#\'%!%9y7=G!}a&Q=F!%9y5=G!#MM&pO2S=O!sP4=A!s5&!$9t$!#6@$3S=PQ8O!#6N&!tD+=PQ=F!#M02T!$arP0Q6{!#Bk%zQ:1O4S=Q!#@A+!$_=2]fp!w9&!#Sz$9@!#Bh0TO2S=S!#9L2!$bt&=T!#A\/!#n,%O4S=UO4S=V!#ByA!#Dd%S=W!#By5=!';^$S=!'4#&S=YO2Q9{!$]\-9xQ<M!$%U$=ZO4Q!#Dc'!t82!#By/NO!#fY-!#>d&!sR&k!#E7,=[!s,%\fvQ23fuQ25ft!#\K,=]!#Bv+!&3#&!#<z==:!#<zM!#CHQ!#;T1!s8%!#B}'S=_!#:x4`!s95a!#CC&a!#CC$b!$?6/!#CC/`!#CC/!#RF-!t:$!#C^,!s\+m!#g2$S=c!#R>0!vP=!w}%=D!#Ha,!vX4!#Rp5;Q<f!uM/dO2S=e!#@{3!#C[0bO2S=!%:'2=;O2Q=fO3dS=!%:'0=b!#C[+!%:'9!u^$!#C[$!%:'/!sa$=i!sa$!%:'<!|L;=WQ85!{m+!{\'!zi%fvQ=e!zf4!%9S1<wQ<pO3Q=D!#Cf-DQ:hQ<vQ1[!#M'&O2S=!%v8$!#4J$Y!w1%f0O2S=l!#@i'!#xL';wQ;wQ<|Q=kQ;xQ:E!#Mt'!$dN'=R!$`-+=XO2Q1[!~F'O!$`$-!s;'Q!$d64q!#4]%!$uC%=n!#8x%!$t~$!$`4,Q!sI&Q!$c~4r!sj&!$r-%=p!#:4$=p!$`@2Q!sI&!$cy2s!sg&!$lk$!$`L0Q!s<'!$ct1t!sZ&!$fG$Q=rO!$ct,!s<&S=s!sW,u!sW&!$e6$Q1D!#rM4!#D67[Q6!%SkD;f1Q69O!$^JY!$YiQ:a!#@<%u!$Yi52tO3Q6F!$Yi6!$YR@!sg$2tQ6HO3Q2wQ!#~?$=u!ss3!#@mJS=v!vs,!$Wk-2!wO&w!$Wn+1!$Wn6Q1w!%SQ%Q:hQ=w!sH/!#@74S=xf0f2fxf3f8O4!#?p,!$VV%!s+$^!s+$_!s+$`!s+$a!s+$!$V9%O8Q=Cg02icS=yQ<v!y91=KQ!#A84rftfqf1f[fifj!#A83!#ez'}Q=D!$$W'=YQ1!$$W,V!#?xO8SQ6~!#?x%sQ9xO4Q!#?8'!#>81=!#|d$9F!#?k0!|$$!$>%9!#@{%S={!#@~&!#@{/!$#?%!sv$!#?sA5!so&|!#?s6!~f&1!$%d't!#?T-!#\J0f!&I/$9C!u<1UO2S=}!tK9!#@-/S!#@-0!#A#/3k!$CV&!s$%fxQ23fwQ25fv!#[u4!#D]E2!uo'Q:0!uL@Q=m!uM/!u@2=W!#a2'=~!#B~/!t}-S>0!#:r9{Q85!x'5!vr/qO2O2S>1!%#i$>2!y\/!s+0!vk2Q!vk1!#`g/3k!#F1,>!#?7$wQ=efvQ25fu!$'N6!#Hc&U!{i8!uV>!yj6m!yj2!uv'!uS'!t`%S>4fwQ23!tc5!#ER&>5Q=\!#>96!#Dr3;!#D]02!s%K8mO1S>!#`|3!#BB,>7!s958!#D|%>8O2O3S>9g02kW!#`}5!sc$!#D`&1Q5HO1S>:!s@$6O1S>;Q3EQ>:Q>;!so%<O2S>=Q47Q=]!#CK/>9O2S>>!#CK2eO2Q>>O3dS>?!#CK/>9!#CK'>@!#CK8!t6$O4O2S>A!#CK-!sa$>A!sa$B!$Qy2>4fwf0!wx5!$Q>&!#|P$=eQ4vQ>:Q19Q><O3O3S>CQ23g02lCQ=dQ22!ul$<!#z,&2O2O5S>DO4!$<&$mjS>!zO,>5!v,&1tQ=]O2O5OD!#Q_,R!#Q~%f0!&=5%;ODi2c3sfE!s5$cOD!s-3i2d3sfA!s5$d!|_'hQ9!&-r$!sq1!sZ%!#8r+N!#8rC!$M%1!|/0]fj!#<c$>F!|%$!$?U,W!#rW;!|s7>F!|s2!$700!%L#0fj!sI$!$DT523!$LI4!}5+GQ1uQ;JfoQ;C!$Vz44eQ;?!vH/!vJ'!se$Tn0112J01!$VR$f0!$4?%!$jI$J!sT,!s0+d!s+$M!st%!s2-M!sv$M!{C't!$ju$!&KC%!&Z1+Q5y!%=>%!&Yo'Q!&L6,6U!s^0!&K{,6V!s^0faQ!&CZ,6f!s]%!#[P&!s='!%>R$Q1^f1!&Ba+S>HQ1^f0!&Od$!sO%i!%=-$>I!#B/%>I!#[y$3O!%,\+oQ!%<~K>!$P2$DQ>HpB!%<~,>KQ6nQ1^fcQ6mO2!#iP%4OQ98Q!':]$!%}}%!$q:$!$4J%!s4&!#4'$LO2S>MO!#xM5!sM+S>!'&K'S>O!#xP54Of0Q!sk$>!'-00!{g,Q1\!sH$O2Q>O!#gf%>NO!%yd,9Y!sG&S>PQ4u!sW+!#CI&>P!t+$!#\w&4OQ8y!tC,eQ98Q!#xz&7w!uw$!$3Q&>L!#4;$QQ8=!s?$=!s9%!t$+QQ>N!#]=2!&+C$FfiQ5]!&+C]T!#96+R!#9I4S!#9I&S!wS%TQ7v!$&L8!sd$!#sd6j!s<$>LO4S>U!&'>P>NO2S>V!&'36E!&'39!&sf+O2S>W!&'3@>TO2S>X!#:]15]O2Q>X!&sR2>T!&sR@!uS$!#:W$Y!#:W/TO1Q>YO3d!#Vy;!&&C$7bO4fjQ>W!&&25!zq$S!xw%!#s+/g0301Q>NQ4sQ11!+>~$>ZQ3BQ>Z!xo&5NO1S>[O1S>!w[$>ZQ>\!x=%]O2S>^O2S>_Q!|m5dO2S>!$[T+!{z&!&v#%!|I'g031Z!#ej%!|>$>^!|S%`!{q,>_!s5&89g032:S>aQ>Ng032f!tu$9Q>]!{h%bg033!{T$>]!|i/bQ>`!%xo4!%t[F>V!%t[1!w1?!|GO!s>=>!%tK,S>!'l33S>d!s95e!|w'e!w`%fg035<Q>a!|y7d!#aB;!t<$!|~$]O4S>g!|~<!&1|6!xJ$S>h!vO=!|~3!s%-5W!u?%iO1S>j!uQ+2S>k!%jP@>fO2S>l!};2>WO2Q>l!};4f!};Bg!};+m!};0fO1Q>m!};?!s+/!%t;185!%t;1!#AG2!%jt$7!w:$n!%}`28V!#A&/gO2S>oO2!%}D'8W!#K=$pO4fkQ>k!%t[<!{m$!#~c0<WQ7`!x#&qQ!}z5]fg!~#$O2S>r!#;k+s!$?i2!&dz&!sp%t!sW%uQ!sO7!su'vQ>s!~s'vO2Q>uQ<\Q1dff!$@567`O2Q!t#'wQ4uff!s5%!~B+wQ>v!#3:,q!s5&!#;u$!u[%3S>xQ<_!ui'!sb,xQ>v!~~3J!#Y+O3Q!%j|&!%Kn'>y!%e4/!#GW1f!#GW%zO2!x;&O4Q9GQ>!&~$;!%i70!#GW&z!#GW1!%da070Q!&Gx%!$mE/!s+/!$XW1WO2S>{!$4w&>|Q5F!&W1$!&V|+k!&T+'>}!#V$$flQ23fkQ25fj!#HA6!&,r6!|32>h!|36!{;;!#p|B;!#6a3!s%$!%0u5?0!s951!#6K%?!#Dq$?2!$Cj;!sd$2O3Q:u!$CR$?3!#61;!&2n7>r!&2\+!un2S?4fk!#@15!#5t+S?5O2S?6!~P4!#5w/?2O2S?7!#5w2kO2Q?7!#5w2?2!#5w@!uV$O4O2S?8!#5w-!s^$?8!#5wJ!|%285!{gK!$_n%!vh1U!{G:>!#aQ/fh!|-%!{2&!zy%S?9!z|$?6!z|5!$DO0>oQ>`O3Q>r!%0N3JQ>~Q!wt$!wR4!zg:2!s57!s;+!#>\65HO1S?:!ze/;!zx3!s$3S?<!{0'!%-v$?=Q5Mg035h!{2&!$r/-!sv$!#>U8!tF$2!%09'!#[#$!s/$!s}%>O4S??!{`&!v#$!%'@'!',g$8UQ>rO3O1S?@Q!'=7:>!$tY,S?AO2S?B!$zQ1?C!{RB=O2S?D!{R2?6O2Q?D!{R4=!{RB!'K_'?E!{R0=O1Q?EO3d!%/18!{O>!#8R1h!#;S&?F!#8R7!z[%f0!zZ;!%/H&?@!#]9%?6!%/8+?>!%/8,?6!'=<6?CQ5bQ?@Q?5Q5YQ?A!%/5%?>Q!'=+'?A!'=+$Q5dQ?@Q!&%B1!xM%>{Q?F!&%B7!sF%9!+Z',j!uj+G!&%:4NQ!#Z<$!~Z6>!#[L:Q!%/4$dO2S?HO2S?I!#[Z/!&#Z0;W!%{R3LQ!%,w%Q6~Q9M!#:o%oQ!'6L,!zF3!#[|5i2e2K!+JZ$e!%yH-!'?v-9=!#Uf,fi!v#&!{}%J!%wT-!$>_%SO2S?K!#Zq+8wQ!'6Z,?IO2S?LO2O1S?M!'6\09QQ5z!s+${Q9Q!#sl06MQ!'%o4kfmf1fTfafc!'%o5?NO!%tP,5wQ9Q!tS'G!u9$1S?O!u7/?L!u+2Q9d!%ze$S?P!ty1?HQ5z!s+${Q?H!$A89!'%@-!'$qD!'#ZC!&~lf!$@UF^O!$=DF6^!'#>k6aQ6bQ!&~g,Q1]f3!|'&Q!$&Y$?Q!&~p]mf1f`fa!&~p5?R!y:3JQ?H!xa%S!%zg4!y%$Q!$cC$!~n&TO1S?U!%z_-5wQ9fQ!${Q$!sK&!#c\&!#}]&2}Q?T!#bk$?W!t,,?VO1S?X!%zW,Q9iQ?T!%zR%?WQ>JQ>Kf0Q9oQ!%v2$!vB$Yf1O3S?ZQ1^Q?YQ9o!&~Q1RO1!&z~$!$wP%R!&~,2`!$wQ%!&|#3!#]v$!$tK0!st$!&{l/SQ=!%t66!$^Y1!#5T1p!#3P&2!$^p1S?[!#5Q+<y!%rl2:7!$<<&Q9BQ:8!#5Q%tQ5Z!$V^27KQ!&q[1!t%5:9O4S?\O4S?]ftQ7S!$S]3S?^Q7VQ7WQ7Y!$p11rQ!&n~$!&nr]!$\s@q!vC,!$\m%<xQ<y!#8k-=U!$[22=1Q!#za%Q9zQ=2!v@%O5fuQ7cft!$p6$?_fs!$p63?^O2S?`!$p6%r!&n92kQ7gQ7l!$m}$?`!$m}0S!&l:,Q7oQ?_!$m}1S!&l'3!&kw0!y\$!wK9Q7uQ!&i6=!z#27|!$eZ5?\!y;$7}!$Y,480Q81Q83!#I{G!wv285!$C_$?a!wb==3O4S?bO4fuQ7}!$Wu<!&fX$!&eB/Q!&e=$:6O2S?cQ1!$Wv51|Q:J!#3m$d!#lU/!%x8$!$;`&8CQ!sF+!&d~6:5!sj%e!$UA'!tC%fQ5zQ:5Q5{Q:5!#=&Eqfsf1fZfgfi!&^{I?!%Fz$?e!$L$58L!sE7?c!s5&!&Q?':6O3S?gQ!&^f$:6!t9-?gQ?e!$Ku4!$G2'!xK>7|!}+2S?h!yb$!x::Q8^Q!&Wq1!sW%!}T0T!#5l5?d!#5]/!$Df$S?ifuQ8!$DB58gQ8hQ!&U{I!$Mp17|!$MV&=SQ=UO4S?j!tr4~Q:4Q!{:'!$C='8!$C=C7{Q=0O3Q?d!#P~3!w9$!uH9Q8rQ!&RI'!sI$!%Rb1?d!%W?&?k!&@~7?l!vC593Q94Q!&OL:!uk;!xk+!#70-!|1&N!|1%m!#74/!v<'f0!v;;L!uE6!%U%%99Q!&Nx3?lQ5bQ?k!&Nx59;Q!&Nb+?k!#LF2!t+&m!&NbL!$7m%!&NX6X!#b$O9@Q9!%P\%9wQ<{O4S?nQ!$;V'!$:N1=!$9s$:!%{0$!s@$!tA$O2S?o!t27K!$=4&S?p!$=7&S?q!$=:/!$UF%O4S?rO!$<7B8!'an%?s!#b}2=s!$</,~!$9;-!$5w0ft!sI%{!u:1WO2S?t!tC9!#=s1!&+F$S?uO2S?v!$8O-!$;$/3k!$xz&O4S?w!z+$zQ23fyQ25fx!z,-!#c@&?x!wwFH!uz'Q:4!u_57|!uP'!uC2=|!$<r7!tp+O4S?y!wC3!wp2!|i6!&Y7$?z!$B7+=!%Y,E!s]%!vV+!$=203k!$B7+S?!uC$S?|fyQ9VfxQ25fw!#Ri-pB!&M,D!$=>%!#49&}!#Il$!&L[<Q!&LV7!x^%~!ug$@0!&LVO!v>$!&LV4@0Q9_f0Q?~Q5zQ?~Q!&L-$?uQ!&IB-?u!#Ma%u!&IB'?u!#=hEwfyf1f`fmfo!&IB3@1!&IB7?~!&IBG!&4I$S@2!uL&S@3O!&IB;!&4`%@4!sS+5!#Ml4@3!#Ml$@!t^-@5O1!#Mi1@!#5D$4Q@6Q9mQ!&G#0!&59%@7O2S@8!&G#3!s9$!#7c$!&Fz,]!#6+PtQ:0!zu%?tQ?sO4S@9!#3J+[O2S@!{_49I!#4a$@;!#3O2y!#qL$@<O2S@=O2Q=W!#4C0]O2S@>!|^99B!s}&?Q=}Q=|O4S@@!sa,YO2S@A!s[4!&EE%@B!#3D&O4S@CO4S@D!#6xA9z!sa&E!#6x21xQ@<!#rw1?p!u>/ZO2S@F!sx4?!sx&G!#7F/yO2S@HO2!#:+$@I!so/!yV$J!to9!v{2!&9w$S@K!#3q/={O4Q!#:J+k!#:3&O4S@LO4O4p+01@Q23f~Q25f}!#7L5@M!y?E:1!vN'Q=z!v'$S@NQ!uy+@GQ7|!uV$O4Q!uF2@;Q=S!tv$S@O!ty,?s!ty/PO4S@Q!wx3@@Q!xa+@B!#7U51]!&=U%S@R!#;q,O4Q@:!vsE!sZ%!vi,W!#9\/k!#9V&O4S@SO4O4f~Q8}f}Q25f|!#7Y-!&Fn-@RQ:CO2Q:DQ:EQ@!$`$&!$`b&@K!&F2/@!&E#&!sa$!s3'O!$`j,!s;&!$`j5!&?j$S@!&C%$S@!&Ax%@!&Ax3Q!sI&!$`j5!%W=$S@V!s-&WO2Q1^Q@W!$`j3!sI&!$`j1!ys%!sb%!$n8$!$`m1!s<'!$`m0p+01!&gs$S@!+}5$Q@Y!#6@+xQ!s<'!sW/B!s9&!s>&:Ep+01!,E3$!v~+p!+#p$!w$,!s7&!w&'!s5/!w+-!s=,!w-2p+01E!tw&Z!v~&Z!sf&!v~+!sK,!w$2p+01!$Gx$S@[!vx&[!vx3!sK,!vz/p!']c$!vo4!s>-!vq-p!'[$$VO2!s0$!vh-!s@,!sP,I!vb,cQ!&7q-K!&7q+!vz$!$^-/W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!$_rMQ8AQ:i!}9$Q:jQ@RQ8`Q!&50]?}!$Gc$:nQ!&3M-XQ?xQ!#BK$0!#BK1Q:tQ!&0u1!#D_C:x!#DD,!#CQ%@\fyQ:~!#CQ3Q;1Q;2Q!&-_I!#Kk17|!#K[&?oQ?rO4S@!+iR9?s!#;@&S@^!#Ga/!$o_%!#=r%!#H~&:~!#H~4!&-_@!vb$!u\9Q;;Q!&'P'!sI$;D!v#6FQ;GQ!&$J:!uO5!u>2:x!u>4S@_fzf0!u@;LQ!&#T$!%~|&!%~g=Z!#AfPF!#A4&!#:r+`!#:r/!#=K1v!#AH%a!#::$x!#::$!#>x0@B!#Qa'@b!xt0!$ez%O4S@c!#PX:!#?S0!#@M&a!#6'+!tH$!#:z0?p!#@//v!tk%t!tk%A!ut7!#<#14!#<#/!#Ns03k!$cc&O4S@d!z5$|Q23f{Q25fz!#?g6e!w@FC!#B=&Q<x!uE$S@f!uH07|!u94!y_2!te-gO4S@!#^Q3!wE2:x!};-!v3E2O2S@i!v6/!$l+/3k!#Up,@!%~k$@kf{Q;\fzQ25fy!#Om0!$RE,;]Q?v!%~C$@!&C//!#Q4%hQ@!%G|%@mO2S@n!#eV1?!%<',;aQ!sF+!%~13?!&[l$O2S@o!#eV'?vO2S@pQ5zQ?uQ@1!#dm3:hQ@!&b[$O2Q@oO!%~14@p!%Ml&!sE/@l!s5&!%MW$!uY%3S@qQ;f!ug'!t9+@qQ@o!#dm2ZQ@eQ!vc%C!vc2Q;kQ!%{C1!x_D!x=%@n!#[Y+?oQ!wq%f{Q;o!wn4Q;qQ;rQ!%yPI!#3117|!~o-!~?@!{X+r!{X085!{X-!|x+;o!|x5!%yP0@i!%yP$@n!#8:&!%#}0fxQ@mQ!%y/2;zQ;|f0fz!%w>?xO2S@s!yy$!$ue%@H!sD$!#6o&\!#6oC!#Jw1!#6P1x!#6P%tO2S@u!#Ml%!#K<$!#Jd$v!ve:?!#5~6t!#5~2|!#3F/!#K:&@s!#Jx%S@w!#J{$!#J0'23!#J04!#5/'!#^>F{!#RX&!#RU&!tN07|!#L@3!xt2!#Kl'O4S@!#@O3!#N1185!#9{9!s+&!#5%17!#86/<{!#^M/k!#:>-z!v,$}Q;of|Q25f{!#4{5!#~I-[!%w>7y!%g+$@{!%w>&@|!#~l+[fyQ1jQ@{!#~k%h!%w>6<8Q<9f0f{!%tZ?[!$#55[!%tZ'!tC$!%tZ0\Q@!#bC&!w&D!#<I-zO2S@}O2S@~!~K/!vL<Q<?Q!%r/1!t>PwO2SA0!#?Q/!t;+<D!wa4SA1Q<GQ<HQ!%pD3{!$:Z%@}Q<KO3SA2!$#G%A0Q1!%p6J!#U%Nf{O2O2SA3!{W-!|t%O5f~Q<N!|v$O5SA4f|!#~p3A1O2SA5!#~p%{!#^~$!yc$A!,}G,A0O1SA7!%p$0A0QA2fPQ!%p$3A!{e%7hQA2QA6Q1]QA6!%p$3A!$h4,!#;w$@}!%p$2A6O2SA8Q4wQ@}!%p$-z!%p$&A9Q<U!s5$!%o{%!%op-A5!$$q0\!$$q$A2Q!$$q$A4!$$q1\!u$$8Q3~QA9!%op1Q<WQA0!%ok$A!--%$!#?4%@u!#>v&SA;!$V92w!%ne&A<Q!sD7!%ok%A=QA!'Bj$:QA=O2QA<Q!%of$w!$VW6!zj$!t#'>Q4u!t6'!#>5&A>QA=!#>q+A:!s5&!$J5$!u>%3SA?Q<_!uL'!sb,?QA=!#>q2]Q@M!z\B!#82-SA@O4f~Q<D!#851Q<dQ!%mR1!#9q$!sW'h!#8f3Q<jQ<kQ!%kWI@9!#8A,;Q85!#d|&@>Q@C!#>l;E!#`/'AA!~]$I!#;c%LO4SAB!#aG&<h!#aG4!$N10@s!%kZ$@u!#>d&<sQ!%i--^!#MQPxQ9s!#h9%oQ@BO!#a_,!#=22]fz!#=|$ACO2SADO2Q=!#u51^O2SAE!sf&!u`%!sr&G!#Md&O4O4SAFQ!#g,@!#iv%SA!#M^6AC!#>^+SAHO2SAIO2Q?s!#<~/;Q@~!#C#$AJ!wf%!t88!#<H/!#s70!#>503k!#iC,AKO!#fD%AQ23!x'%25f~!#?U4!t]'D!zD$!xX=Q=8Q!%fd1!#jK:@EQ=:!#ir$!ya2!t+'=;!y^4Q==Q=>Q!%dq=!w[;AGQ85!v|+!vk'!ux/=;!ux8!%dw@@=!%V/$A!wG%Z!$4#1ACQ=BO2SAMO2SA!$yY0DQ@<!#MR+=EQ!sF+!$4&3@<!%bE&AO!#MR'@=O2SAPQ5zQ@<Q5{Q@<!%bE@!%E84\Q=H!'q}I9f5Q:^!%b@y7!%b@f!'p}$:bO!%b@H!$I]E!'s=4!%_P$!%_RYV!s+$PSAQ!wa7`f5Q=L!#fI$8JQ!%F,$!#h'%^Q1\!%_I&6dQ1^f3f5!sA+]f5f6O2!-;x$!$J=,5!#5?%R!#h+$AR!%_jD!&wFC!%_v%A!#|0$f}!#|2,|f~f{f1f>fqfsftO;!#GK/!$:x7AP!%_z&AO!$:x5APQ!%_o%!sE/AL!s5&!$6M$!}8%3SATQ8O!}F'!#=>+TQAO!#=>2_!#9TP!$5J$K!#6E$@G!#7,-!#x/2]f{!w;&U!#OZ'!#9Q-_O2SAV!#4G2!#{f%!#8E/!#TF%!#7N$W!#9_A!#;D%SAX!#9_6!#ql$SA!,n+&SAZO2!#;m4A3!#bT$A[O4Q!#;F'!t82!#9_/V!#9_/!#7q&!sR&k!#;r+SA\!s,%!#p{%!#9b$AQ25!#6p%!#JR+^!#9h1!#7u==:!#7uSQ=bQ!%]K1!t/>!ub%AN!#=+,!t78e!#9-6Q=gQ=hQ!%[^=!xD;AXQ85!we+!wT'!va%!v^%!t@%!v^6!$?P1AD!%[g$AN!%[g3ACQ1[!#?j&O2SA_Q!#:%'AZQ!%[]<AHQA_!%[]%A!#uy1!z%$!#uw&AYO2!t2$!#y'&!#yq-!s;&!#yq5|!|N&!,G6$SAa!#4k%!#hD$!#yq-!sI&!#yq5}!sj&!+q6%Ac!#6#$Ac!#yq3!sI&!%[]2~!sg&!&cE$!#yn1!s<'!#yn4@!s]&e!sG%Ae!#yn-!s<'1!#zG0|O!#yn+!%UJ0vQ!%VW$p+01D!%VZaAMQ=yQAC!t11AQQ!#7o&~!#7o,}!uB$f|f1f?frftfu!#7r3!#6]'IQAN!#_u'A!#7e$!#_u&a!#6eO=WQ<x!#6e%:Q@?O4Q!#6$'!#5-1AbO2!}K&!#6[-aO2!t+7K!#7e&SAf!#7h7!#^Z%!ss$!#6fAw!to%!#6c5!y_&!{Q&2Q@;!#6D-!#Ix0f!+Vl$?p!u61`O2SAg!tH9!#6v/Y!#6v/!#7o03k!#sE&!s$%!yT$!#6p%C!#38%B!#IW5!wfD<{!uu+@F!uU@QA`!uV/!uI2AX!#Nc7!u'-SAh!#5p9fQ85!#<p?f|!#<e'SAi!yY/!s+0!vn2X!#:f0!#<y/3k!#<y+SAj!vq'C!#7'%B!vq&A!#br6!#?V&`!{o8!u\>!yv6`!yv3!u|&!u\'!ti%SAk!xW&3!tl;!#gg&AlQ!#<~&!#9F9Q>9!%S<$QA^Q>?Q>@Q!%S$4!t?&f0!t>;!#{}&>CQ23Q!%RR%Q!%RM'`QAlQA^Q!%RM$A^!%RM2AU!%RM5!s-$c!s-:!%R?,@!+ss$!%R?@Y!#mLDf!#z~:Q=!$LP%!#p:+g!#Y5;B!xF6=!#m<2!#j#0!$Oz0fu!sI$!#sF523!#x64!~8-@_fzQ;C!$$b4!%R2xe!st%!s2-!s++012!$T;&?J!%QX-!$ue-?M!%R809QQ!$tW,?O!s^0!$t?,?P!s^1?HQ!$n{,?S!s^&!$H8&?!%S%%!s4&V!$G#-!s:&T!s:$SAm!s7'X!$Gv,g036Z!$n9+AmQ6kQ6lQ?ZQ6OQ9oQ?YO2!$G$/RQ!'`U:!&l_@o!$iY+!&lY0!z$,9|Q!'_41:@!&F+&Q9IQ:A!#6[$fsQ?B!'^W5!#>X/g037<!'cX%!#Q4%q!s0'!s;-Q1[!'\%&An!#Pf0Q:E!']@%!'Z2+s!$;D-!s_&O2QAn!#DJ/!s?&!'Z'2!'\K%Ao!#D>%!%l6$!#D>,!sH&!'Z'2!'\J%A!%xi%A!%xi3!sH&!'Z'/!&J'&!'Z'/v!sN3[!$WD%fw!sM+5dg037m!$W]&AqeQAq!+M'865!#YnG!+}o+9O4f3Q!,2~-!&:3]:a!'R[$ArQ6JQ8G!#Y'f8FQ6AQAr!srIg039W!u5_!,0|%!#ZC,!#[dE!'y&&!&?$E!,2t,?!+N/Z!xi06OQ;{!#Zw%!+q?$1^f3Q8IO2Q!-m0'2f3O2f4O!&;e'!sR$f!~[%1^Q1bf4O2f7!#ZQ1!#Z]BPf0Q:dfxfwfyf9fDfjfm!$WP&Q:d!#7F$!$A`-!#Jl5i2f6__sat!$A9$!-9L$;!$AG%!#8BA!#9@9!sJ%!#9@/!s-1!s+$!%dR;!s|:M!s|+!#Kx%i2g4HDR!st%g!st'012gi2h4HDR!-Ub$h!%bu$n201100001012!s/$00i2i4HDR!#Mh$i!sh-ii2j4HDRa!s4$j!sh?k4HDR!'S6$k!uH-k!-Ja%o!#?n11v!-HR0!#>v/!-_w$|O2SA!#6-%!#5e$fg!-6I+AsO2Q2B!-Hk+!#9G+O!sU'!-`s%~!-jD4OOfRQ23fQQ25fP!#?>81v!-R6<!-oi0Q1]fN!tC'!-`s%~!tA3fROOfQQ2:fPQ25fO!#@7/i2l3_H!%gD$li2m2_H!s2$m!w9+0!w93!sF$;i2n3AZ!s3%n!sSEo3AL!}t%o!sS?!ym%p2R!-\N$pi2q4RIMG!s4$qi2r2DJ!s2$ri2s3SB!t{%si2t3SB!t;%ti2u2MS!s2$ui2v2ND!s2$vi2w2HI!s2$wi2x2!t^&xi2y2A!%j8$yi2z3HDR!s3$zi2{3I6!#K>${i2|3I3!#HE$|i2}3idx!s3$}i2~6neede!+l<$~i302m!{a$30i312SB!s2$1i321!{6$!sl&4i332fc!s8$3i341F!s1$4i352t6!s2$5i362t5!s2$6i372t!t\$37i382t!yI$38i393s11!s3$9i3:3s1!v$$3:i3;2s9!s2$;i3<2s8!s2$<i3=2s7!s2$=i3>2s!t0%>i3?2s!t0%?i3@2s!t0%@i3A2a!sV%Ai3B2a!tl%Bi3C2a!sb%Ci3D2a!sb%Di3E2a!sb%Ei3F2a!ug$3Fi3G2a!tw%Gi3H2a!tv%Hi3I2!-b;$3Ii3J2s!s>%Ji3K2t!sb%Ki3L2t!sJ%Li3M2t!sJ%Mi3N2tp!s2$Ni3O2g!s2%Oi3P2s!s2%Pi3Q2r!wA%Qi3R3RN!yg$3Ro").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition wpiece_ok (iv : Z * Z) : Prop := AIMG_HI <= fst iv \/ (0x1aa848 <= fst iv /\ snd iv <= 0x5fa890).

Lemma disjoint_img2 : forall W A n, Forall wpiece_ok W -> 0 <= n ->
  (A + n <= 0x1aa848 \/ (0x5fa890 <= A /\ A + n <= AIMG_HI)) -> disjoint_from W A n.
Proof.
  intros W A n HW Hn HA. unfold wpiece_ok, AIMG_HI in *. induction HW as [|[lo hi] W H1 H2 IH]; cbn in *; [exact I|]. split; [lia| exact IH].
Qed.

Lemma poison_cells_frame2 : forall m m' W,
  poison_cells m -> munch W m m' -> wmono asegs m m' -> Forall wpiece_ok W -> poison_cells m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_aalloc2s ()) [] "#$6rp%1p%2p%3p'2g001WS10g002:S11g002XS12Q!s%1g003=S13O1O1O1S14O1S15!s4'6O1g0053Q10Q11Q!sD%7O1O1pB1000S18Q18g00TLS19g03:;O1g03;[S1:f2!s2$=Of1f3f2O3g03?1g007WS1;f4f3O3g025Gg00mag005US1<Q1<O2g03@S!sF%0CfS1=g0063S1>Q1;f6g009?S1?!u;/4NS1@!s4$@Q!s/,2!s%7!sD+!uk$S1AO1S1BO1S1CO1S1D!us%!uy'E!s5/!s;'Fg009]S1Gg00:=S1Hg00;`S1Ig00=CS1JQ16Q!to-!ta1@!s;1!sD5!s/%!wZ+K!tO5L!s93!s$$2O1Q1GQ1HQ1IQ!tS9@!v?=!s>%!uz$M!t,8!t7e@!sJ1B!su%S1NO1S1O!t?=S1P!tBG!v\/2!tN1N!sy5QO1S1R!s:-!t0C!sp%Q!sn0!sZF!t1-S1SO!{|$0=iS1TQ1HO1O3!s$,S1UO4S1VQ1=Q!{S&!vw7!s2+!z[8W!u;F!xi2!sA/D!sz7X!s70!uk$!u4'S1YO4!u#?2Q!se1S1Z!tpL!yP5!u3/!}p$[O1S1\!t%']O1!s$<!wr@@!tG:!s2%!s}D!x:,S1^!v-2P!ueC!s%D@!s%O3!tz>!vB$_!sGA!xO5`!uG2S!uG7@!s%~!u%F!s$@S1a!xn8g00?CS1bO2O1S1c!sD'c!x>/O3S1d!{H;!to+!s22!s%%!#5$?e!t<%g03BM!t\$7!s~$3!wE5fO4!|k9!tR+!s/+!#8f7S1g!wwja!t,7!s$4!u52hO4O2!s$'S1i!vh$VQ1iO2f3!uO&8Q1FQ1U!w,/9Q1WQ!#3b09Q1ZQ!|m19!|m$`!s92SQ!wy19Q1eQ!vf-9Q1gQ!tg1!sS,:!tG'S1j!s<0!tJ3:!tJ5:!tJ5:!tJ2:!tJ3S1k!sT0!v#-jQ1kO2O2f0!sE&<!v35=!tg5=!tg5=!tg5=!tg2=!tg3!sQ,>!t2'S1l!s<0!t53>!t55>!t52>!t51S1m!sR0!xu3>!uh0lQ1m!s^%!v1+@!uv5A!tg5A!tg5A!tg2A!tg1!sO,B!su'S1n!s<0!sx3B!sx2B!sx/S1o!sP0!u_3B!xI5B!uQ0nQ1o!wa'!ut+D!ua5E!tg5E!tg2E!tg/!sM,F!s`'S1p!s<0!sc0F!sc,S1q!sN0!uJ3F!uJ5F!wu5F!u:0pQ1q!u]'!u_-H!uL5I!tg2I!tg,!sK,J!sK'S1r!s9,!sN%S1s!sO0!u53J!u55J!u55J!wI5J!t{0rQ1s!uH,!uJ-L!u72M!tg,tg01_@S1u!sA,!tl3M!#4V+v!s<0!}a'w!s<0!{%'x!s<0!x^'y!s<0!vP'zQ1tO2S1{O2S1|O2S1}O2S1~O2g03D0S20!u=$fN!tn'fEfJfIg03E_S21fLQ1Fg00VHS22g00VhS23Q1UO1O1S24fHQ1Tg00[lS25O1Q19Q25O1g020PS26Q1<O1g00]6S27!s3+TS28g00^8S29!s;'^cS2:g00_BS2;Q2;g00_bS2<g00`BS2=Q1<g00b3S2>Q1<Q1bO2S2?g022ZS2@Q!s<&!#<H$\!tk%AO2S2BO4g00c=S2CO7g00c]Q!tC&Q2<O2S2Dg00d?f0f2g00e1g00eKS2Eg00ekS2FO2g00>IQ!s8$fKf0f2O2Q2FO3dg00g7!t[%f1O3O4S2Gi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00AfS2HQ1bQ2AO2f0i237__arith!sI$3Q!sD&4O2eQ1TQ!w,/Q!w$&Q!v{+39WS2I!uY,:Q!vl$Q2<Q28!s=9!vy&`mS2JQ1<!vi'FO2S2KQ2BO3S2LQ!w&3!#@F4!#@^4!s+%!#Q?B1S2MO2S2NO4Q!wk%21RS2O!u;T!to7!tr;@!s+1!s%+K!t{C!s$'S2PO2S2Q!v7$K!u1&!tmB!vd;!s%A!#CI4[!tmE!s$%S2RO2S2S!tm&O7O7Q2DQ2G!z]%!zQ%!zH+DAS2TQ2Hg00AIS2UQ1F!zS$S2VQ2M!#77$2HQ2P!y3&W!s4$VQ2R!#5j&!zp'T!s@$!sg%2g00o@S2XQ!s%~!s%Tg00o_S2Y!vP5Z!s95!w64S2\!s93!s$F2S2]!vg,!v\%]g00GhS2^!va%e!vZ14O2S2_!sZ3_Q!sU+O6O:Q1uQ1vQ1~Q!#7q/WQ1YfAfJfIQ!#7l$WQ22Q23Q1!uk$S2`fH!#3VB!{6B?!{614O1S2aO2S2b!{v+!z'9!#5&&a!yK,S2c!s<'`!#5@EQ!#5;UQ!#56/WO2S2dQ2bO3S2e!u@$!#40&Q!#4'W!~i%d!~iI!t?%!}OG!y$-W!vP$S2f!}E3!uB$g!s4$f!}E?!xq%ZO1S2hO2S2i!so,!sd%iQ!zH7W!wZ$S2j!sU3j!zH6wQ1}!zH1ZQ1^f=!zH-Z!zH'^!zH%k!zHs5O1S2lO2S2m!zHJl!vN/!s9%k!zE~!zE,ZO2S2nQ2mO3S2o!zEln!zEIo!zEWZ!vM$S2p!zE3!uB$q!s4$p!zE?!xn%[!#5i$r!sl,!sa%r!zB8Z!wW$S2s!sU3s!zB6xQ1|!zB1PQ1`f9!zB-P!zB'`!zB%tfHQ!#41+t!xj~!xj,PO2S2u!#41%v!xjlu!xjIv!xjWP!#41%w!xj3!uB$x!s4$w!xj?PQ!#4%$y!sg,!s\%y!xe8P!wR$S2z!sU3z!xe6yQ1{!xe1SQ1df5!xe-S!xe'd!xe%{!#4%r\O1S2|O2S2}!#4%I|!#4%4{!z=~!z=,SO2S2~Q2}O3S30!z=l~!z=H!t?&!z=RS!vM$S31!z=3SO2S3!vq$31!z=?!xn%\O1O2S33!sl+!sa&3!zB8S!wW$S34!sU34!zB6zQ1t!zB1eQ1ff1!zB-e!zB'f!zB$35!zBs3!uU%6!z?I!sX+!zD235!zD~!zD,eO2S37Q36O3S38!zDk37!zDI8!zDWe!w+/9!zI3!uG$:!y7$9!zI?!xu%XQ!#KK%2S3;!yw,!sf%;!zN8e!wa$S3<!sU3<!zN2!zE0gQ1hf0!zE-g!zE'h!zE%=!#;H-3=!xk~!xk,gO2S3>!#;H$3?!xkl>!xkI?!xkWg!#;H$3@!xf3!uB$A!wO$@!xf?g!#;H$3B!x,,!s\%B!x\8g!wR$S3C!sU3C!x\1O4!s$,i242P7pB0124i252P6!s2$5f1f0O2n211100001012!s/$00i261H!sK$6i272P5!s2$7!sW=!sR'82P4!s2$8!sRE92P3!s2$9!sRE:2P2!s2$:!sRE;2P1!s2$;!sR=Q1:f5O1ei2<2HW!sT$<i2=2WM!s2$=i2>2MU!s2$>i2?2PC!s2$?i2@1!sU%@i2A2m'!s2$Ai2B1m!s1$Bo").
Qed.

Lemma premap_cells_frame2 : forall m m' W,
  premap_cells m -> munch W m m' -> wmono asegs m m' -> Forall wpiece_ok W -> premap_cells m'.
Proof.
  intros m m' W PC MU WM HW. unfold premap_cells in *. destruct PC as (P1 & P2 & P3 & P4 & P5 & P6 & P7).
  repeat lazymatch goal with |- _ /\ _ => split end;
    first [ apply premap_canary_any
          | (eapply rw_cells_transport; [eassumption | exact MU | exact WM | apply disjoint_img2; [exact HW| cbn; lia| cbn; unfold AIMG_HI; lia]]) ].
Qed.

Lemma arelro_frame2 : forall m m' W,
  (forall i, ARELRO_LO <= i < ARELRO_HI -> m (wa i) = None) -> munch W m m' -> Forall wpiece_ok W ->
  forall i, ARELRO_LO <= i < ARELRO_HI -> m' (wa i) = None.
Proof.
  intros m m' W RR MU HW i Hi. rewrite <- (RR i Hi). pose proof (MU (wa i)) as E.
  unfold ARELRO_LO, ARELRO_HI in Hi. rewrite wa_unsigned in E by lia. apply E.
  eapply disjoint_outside with (a := i) (n := 1); [| lia]. apply disjoint_img2; [exact HW| lia| unfold AIMG_HI; lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma land_lnot7_eq : forall n, 0 <= n -> Z.land n (Z.lnot 7) = n - n mod 8.
Proof.
  intros n Hn. rewrite <- Z.ldiff_land. change 7 with (Z.ones 3). rewrite Z.ldiff_ones_r by lia.
  rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia.
Qed.

Section WithDepot.
Variable DI : ADepotIface.
(* [comment removed for export] *)
Hypothesis PR : poison_remap_stmt.

(* [comment removed for export] *)
Notation allocBC_WS L sp a ms :=
  ([(bv_unsigned sp + -128 - ADEPOT_STACK, bv_unsigned sp + -128); (a + 6128, a + 6144);
    (shad a + 512, shad a + ms / 8);
    (ADEPOT_LO, ADEPOT_HI); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608)]%Z) (only parsing).

Definition allocBC_postS (L : alayout) (RNG : footprint) (sp gp tp : word) (F : bvmap 5 word) (fc : bv 32)
    (n S t a ms lo : Z) (m : amem) (RNG' : footprint) (m' : amem) : machine_state -> Prop :=
  fun ms' => exists (id : Z) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 t3 t4 t5 t6,
    let AB := a + 4096 in let UB := a + 6144 in
    ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0 t1 t2
                  (Z_to_bv 64 (ms - 4096)) (Z_to_bv 64 n) a0 a1 a2 a3 a4 a5 a6 a7
                  (Z_to_bv 64 AB) (Z_to_bv 64 (needed_size n)) (Z_to_bv 64 UB) (Z_to_bv 64 (a + 6128)) s6
                  (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 (UB + n + 7)) (Z_to_bv 64 t) (Z_to_bv 64 1)
                  t3 t4 t5 t6)
             F (Z_to_bv 64 0x3d6e0) fc None m' (seg_rom asegs)
    /\ fp_le RNG RNG'
    /\ munch (allocBC_WS L sp a ms) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp + -128)
    /\ 0 < id < 2^31
    /\ rw_cells asegs m' (a + 6128) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 (hdr_b1_mid 0)); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 id)]
       (* [comment removed for export] *)
    /\ fill_at m' (shad a + 512) 256 0xfa
    /\ rw_cells asegs m' (shad UB) [CB (Z.to_nat (shlen (n - n mod 8))) (repeat (Z_to_bv 8 0) (Z.to_nat (shlen (n - n mod 8))))]
    /\ (n mod 8 <> 0 -> rw_cells asegs m' (shad UB + shlen (n - n mod 8)) [C1 (Z_to_bv 8 (n mod 8))])
    /\ fill_at m' (shad UB + granules n) (ms / 8 - 768 - granules n) 0xfa
    /\ ADEPOT DI L m' /\ poison_cells m' /\ premap_cells m'.

Lemma allocBC_sec : forall (L : alayout) RNG (R : Type) (k : AM R) (Q : R -> footprint -> machine_state -> Prop)
    sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (n S t a ms idx SB lo sz pc : Z) (tb : list word) (tr : list Z) (fr0 : list byte)
    (ra0 s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v : word),
  let AB := a + 4096 in let UB := a + 6144 in let size := needed_size n in
  stk asegs m lo (bv_unsigned sp + -128) -> ATOP <= lo -> lo <= bv_unsigned sp + -128 - ADEPOT_STACK ->
  mem_inv asegs m ->
  tp = Z_to_bv 64 ATP ->
  1 <= n <= AREQMAX -> is_primary n = false -> ms = sec_map_size n ->
  (* [comment removed for export] *)
  a mod 4096 = 0 -> ablk a (a + ms) -> a + ms <= ATOP ->
  (a + ms <= SB \/ SB + 137438953472 <= a) -> 0 <= SB -> SB + 137438953472 <= ATOP ->
  (a + ms <= t \/ t + 4096 <= a) -> (a + ms <= al_ctx L \/ al_ctx L + 65536 <= a) ->
  (a + ms <= al_nodes L \/ al_nodes L + 1048576 <= a) -> (a + ms <= al_store L \/ al_store L + 8388608 <= a) ->
  (* [comment removed for export] *)
  rw_cells asegs m (bv_unsigned sp + -128)
     [CB 8 fr0; C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 16); C8 s11v; C8 s10v; C8 s9v; C8 s8v; C8 s7v; C8 s6v; C8 s5v;
      C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra0] ->
  (* [comment removed for export] *)
  rw_cells asegs m a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 idx)] ->
  rw_cells asegs m (a + 6128) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ->
  rw_cells asegs m (shad AB) [CB 256 (repeat (Z_to_bv 8 0) 256)] ->
  rw_cells asegs m (shad UB) [CB (Z.to_nat (shlen (n - n mod 8))) (repeat (Z_to_bv 8 0) (Z.to_nat (shlen (n - n mod 8))))] ->
  (n mod 8 <> 0 -> rw_cells asegs m (shad UB + shlen (n - n mod 8)) [C1 (Z_to_bv 8 0)]) ->
  (exists junk, rw_cells asegs m (shad UB + granules n) [CB (Z.to_nat (ms / 8 - 768 - granules n)) junk]) ->
  (* [comment removed for export] *)
  poison_cells m -> premap_cells m -> (forall i, ARELRO_LO <= i < ARELRO_HI -> m (wa i) = None) ->
  rw_cells asegs m 0xd61cd [C1 (Z_to_bv 8 1)] (* [comment removed for export] *) ->
  rw_cells asegs m 0xd5338 [C8 (Z_to_bv 64 SB)] -> rw_cells asegs m 0xd5358 [C8 (Z_to_bv 64 4096)] ->
  rw_cells asegs m (al_ctx L + 8) [C4 (Z_to_bv 64 0)] -> rw_cells asegs m t [C8 (Z_to_bv 64 (al_ctx L))] ->
  AIMG_HI <= al_ctx L -> al_ctx L + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP ->
  sclr t 4096 -> sclr (al_ctx L) 65536 -> sclr (al_nodes L) 1048576 -> sclr (al_store L) 8388608 ->
  (* [comment removed for export] *)
  rw_cells asegs m S [C8 (Z_to_bv 64 (S + 16)); C8 (Z_to_bv 64 sz)] ->
  sz = 1 + Z.of_nat (length tr) -> sz <= 255 ->
  u64arr asegs m (S + 16) tb -> length tb = 255%nat -> map bv_unsigned (firstn (Datatypes.S (length tr)) tb) = pc :: tr ->
  In (pc :: tr) (al_U L) -> bv_unsigned sp <= S -> S + 2056 <= 2^47 ->
  ADEPOT DI L m ->
  AIMG_HI <= al_nodes L -> al_nodes L + 1048576 <= ATOP -> AIMG_HI <= al_store L -> al_store L + 8388608 <= ATOP ->
  (* [comment removed for export] *)
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG S 2056 ->
  rng RNG (al_nodes L) 1048576 -> rng RNG (al_store L) 8388608 -> rng RNG (al_ctx L) 4096 -> rng RNG t 4096 ->
  rng RNG a ms -> rng RNG (shad a) (ms / 8) ->
  (* [comment removed for export] *)
  (forall RNG' m' id rax t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s6' t3' t4' t5' t6',
     allocBC_postS L RNG sp gp tp F fc n S t a ms lo m RNG' m'
        (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0' t1' t2'
                  (Z_to_bv 64 (ms - 4096)) (Z_to_bv 64 n) a0' a1' a2' a3' a4' a5' a6' a7'
                  (Z_to_bv 64 AB) (Z_to_bv 64 size) (Z_to_bv 64 UB) (Z_to_bv 64 (a + 6128)) s6'
                  (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 (UB + n + 7)) (Z_to_bv 64 t) (Z_to_bv 64 1)
                  t3' t4' t5' t6') F (Z_to_bv 64 0x3d6e0) fc None m' (seg_rom asegs)) ->
     0 < id < 2^31 ->
     implS asegs RNG' (aembed ATOP k) (epostF Q)
        (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0' t1' t2'
                  (Z_to_bv 64 (ms - 4096)) (Z_to_bv 64 n) a0' a1' a2' a3' a4' a5' a6' a7'
                  (Z_to_bv 64 AB) (Z_to_bv 64 size) (Z_to_bv 64 UB) (Z_to_bv 64 (a + 6128)) s6'
                  (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 (UB + n + 7)) (Z_to_bv 64 t) (Z_to_bv 64 1)
                  t3' t4' t5' t6') F (Z_to_bv 64 0x3d6e0) fc None m' (seg_rom asegs))) ->
  implS asegs RNG (aembed ATOP (poison0 UB (Z.land n (Z.lnot 7)) k)) (epostF Q)
    (MS (mkR (Z_to_bv 64 0x3d434) (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0 t1 t2
              (Z_to_bv 64 0) (Z_to_bv 64 n) (Z_to_bv 64 AB) a1 a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 8) (Z_to_bv 64 size) (Z_to_bv 64 (rz_size n)) (Z_to_bv 64 n)
              (Z_to_bv 64 AINSTANCE) (Z_to_bv 64 S) (Z_to_bv 64 (-8)) (Z_to_bv 64 7) (Z_to_bv 64 t) (Z_to_bv 64 1)
              t3 t4 t5 t6)
        F (Z_to_bv 64 0x3d434) fc None m (seg_rom asegs)).
Proof.
  intros until s11v. cbv zeta.
  intros ST CEIL LO MI TP N PRIM HMS AAL ALO AHI DJSB SB0 SBH DJT DJC DJN DJS FR HDRP HDR SHL SHU SHP [junkT SHT] PC PMC RELRO PP I32 I64
         CT8 TT0 CX0 CX1 T0 T1 SHT0 SHC SHN SHS SS SZ SZB TB LTB TRF TRU SPS S47 DEP N0 N1 R0 R1
         RIMG RSTK RS RNO RST RCTX RT RA RSA KONT. band_lin.   (* [comment removed for export] *)
  unfold AIMG_HI, AINSTANCE, AREQMAX in *.
  pose proof (sec_facts n ltac:(unfold AREQMAX; clear -N; lia) PRIM) as (NB & RZ & RSE & RSR & RSM & NSE & MSE & MSR & MSM & MSB). rewrite <- HMS in MSE, MSR, MSM, MSB.
  word_range sp SPR.
  destruct PC as (PC1 & PC2 & PC3 & PC4 & PC5 & PC6 & PC7).
  rewrite (land_lnot7_eq n) by (clear -N; lia).
  (* [comment removed for export] *)
  pose proof (ablk_lin _ _ ALO) as (ALO1 & AZ0 & _ & _). unfold AIMG_HI in ALO1.   (* [comment removed for export] *)
  destruct (ablk_int _ _ ALO) as (kA & ABND & ABNDa & ABNDb & ABNDc & ABNDd).        (* [comment removed for export] *)
  assert (SG : shad (a + 4096) = shad a + 512 /\ shad (a + 6144) = shad a + 768 /\ 0x800c7c00 <= shad a /\ shad a + ms / 8 <= 0x10007fff8000
               /\ 0 <= shlen (n - n mod 8) <= granules n /\ granules n <= shlen (n - n mod 8) + 1 /\ 768 + granules n + 256 <= ms / 8
               /\ shlen (n - n mod 8) = (n - n mod 8) / 8 /\ granules n = (n + 7) / 8).
  { unfold granules. rewrite !shad_div, !shlen_div. unfold ASHOFF. clear -AAL ABND ABNDa ABNDb ABNDc ABNDd AHI N RSR NSE MSR MSM. Z.div_mod_to_equations. lia. }   (* [comment removed for export] *)
  destruct SG as (SG1 & SG2 & SG3 & SG4 & SG5 & SG6 & SG7 & SG8 & SG9).
  destruct (ablk_shad_int _ _ ALO ltac:(clear -AAL; Z.div_mod_to_equations; lia) ltac:(clear -MSB; lia)) as (kS & ASD & ASDa & ASDb & _ & _).   (* [comment removed for export] *)
  destruct (sclr_int _ _ SHN ltac:(clear -N0; unfold AIMG_HI in *; lia) ltac:(clear -N1; lia)) as (kN & NBND & NBNDa & NBNDb).   (* [comment removed for export] *)
  destruct (sclr_int _ _ SHS ltac:(clear -R0; unfold AIMG_HI in *; lia) ltac:(clear -R1; lia)) as (kR & SBND & SBNDa & SBNDb).
  pose proof (munch_refl (allocBC_WS L sp a ms) m) as MU. pose proof (wmono_refl asegs m) as WM.
  (* [comment removed for export] *)
  box TT0. box CT8. box DJT. box DJC. box DJN. box DJS. box DJSB.
  box SHP. box PMC.
  iprefix.
  snapshot [(a + 6128, a + 6144)]%Z MUh WMh.
  (* [comment removed for export] *)
  snapshot [(bv_unsigned sp + -128 - ADEPOT_STACK, bv_unsigned sp + -128); (a + 6128, a + 6144); (shad a + 512, shad a + 768);
            (ADEPOT_LO, ADEPOT_HI); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608)]%Z MUq WMq.
  step. step. if_cases K0; zify_cond K0. { exfalso. clear -K0 ALO AHI MSR NSE RSR ALO1; lia. }     (* [comment removed for export] *)
  zstep. rewrite RZ. setreg 20 (Z_to_bv 64 (a + 6144)) ltac:(f_equal; clear; lia).   (* [comment removed for export] *)
  zstep. zstep.                                                   (* [comment removed for export] *)
  step. if_cases K1; zify_cond K1.                                (* [comment removed for export] *)
  2: { exfalso. apply K1. change 7 with (2^3 - 1). rewrite zb_land_mask by lia. change (2^3) with 8. clear -AAL. Z.div_mod_to_equations. lia. }
  zstep.                                                          (* [comment removed for export] *)
  step. if_cases K2; zify_cond K2. { exfalso. clear -K2 NSE RSR MSR AHI ALO N ALO1; lia. }   (* [comment removed for export] *)
  lstep.                                                         (* [comment removed for export] *)
  zstep. zstep. zstep. zstep. zstep.                             (* [comment removed for export] *)
  rewrite (Z.shiftr_eq_0 n 32) by (try lia; apply Z.log2_lt_pow2; lia).
  rewrite (Z.shiftr_eq_0 n 48) by (try lia; apply Z.log2_lt_pow2; lia).
  sstep. step. step.                                             (* [comment removed for export] *)
  step. if_lit.                                                  (* [comment removed for export] *)
  zstep. zstep. step. zstep.                                     (* [comment removed for export] *)
  sstep.                                                         (* [comment removed for export] *)
  step. if_cases K3; zify_cond K3. { exfalso. clear -K3 T0 SHT0; lia. }   (* [comment removed for export] *)
  carry TT0 MUh WMh ltac:(with_box DJT lia).
  step.                                                          (* [comment removed for export] *)
  carry CT8 MUh WMh ltac:(with_box DJC lia).
  lstep. zstep. step.                                            (* [comment removed for export] *)
  step. step.                                                    (* [comment removed for export] *)
  clear TT0 CT8.   (* [comment removed for export] *)
  (* [comment removed for export] *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (DEP' : ADEPOT DI L mm) end.
  { eapply (adi_frame DI); [exact DEP | exact MUh | exact WMh |].
    apply Forall_cons; [|apply Forall_nil]. cbn [fst snd].
    intros x Hx. pose proof DJN as X1; unbox X1; pose proof DJS as X2; unbox X2. clear -Hx X1 X2 SHN SHS ALO MSB ALO1. lia. }
  clear MUh WMh. box HDR. box HDRP.
  box SHL. box SHU. box SHT.          (* [comment removed for export] *)
  box FR. box PC1. box PC2. box PC3. box PC4. box PC5. box PC6. box PC7. box PP. box I32. box I64.   (* [comment removed for export] *)
  snapshot (adepot_W L (bv_unsigned sp + -128)) MUd WMd.
  step. call_sp ((adi_put DI) L RNG).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- _ = 1 + _ => exact SZ
       | |- u64arr _ _ _ _ => exact TB
       | |- length _ = _ => exact LTB
       | |- map _ _ = _ => exact TRF
       | |- In _ _ => exact TRU
       | |- ADEPOT _ _ _ => exact DEP'
       end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- rng _ _ _ => solve_rng
       | |- _ => unfold AIMG_HI; clear -SPR CEIL LO SPS S47 SZB N0 N1 R0 R1 SHN SHS CX0 CX1 T0 T1; lia
       end.
  all: match goal with |- evtF _ _ _ _ => idtac | |- ?G => idtac "REM-DEPOT" G end.
  (* [comment removed for export] *)
  lazymatch goal with H : 0 < ?i < 2 ^ 31 |- _ => rename H into IDR end.
  lazymatch goal with H : ADEPOT DI L _ |- _ => rename H into DEP2 end.
  snapshot [(bv_unsigned sp + -128 - 592, bv_unsigned sp + -128); (a + 6128, a + 6144); (shad a + 512, shad a + ms / 8)]%Z MUp WMp.
  carry HDR MUd WMd ltac:(pose proof DJN as X1; unbox X1; pose proof DJS as X2; unbox X2; clear -X1 X2 SPR CEIL LO AHI ALO SHN SHS MSB ALO1; lia).
  carry HDRP MUd WMd ltac:(pose proof DJN as X1; unbox X1; pose proof DJS as X2; unbox X2; clear -X1 X2 SPR CEIL LO AHI ALO SHN SHS MSB ALO1; lia).
  carry FR MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia). carry PP MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia).
  carry I32 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia). carry I64 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia).
  carry PC1 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia). carry PC2 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia). carry PC3 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia).
  carry PC4 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia). carry PC5 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia). carry PC6 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia).
  carry PC7 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia).
  carry SHL MUd WMd ltac:(clear -SPR CEIL LO ALO1 AHI MSB SG1 SG2 SG3 SG4 SG5 SG7 NBND NBNDa NBNDb SBND SBNDa SBNDb N1 R1; dlia).   (* [comment removed for export] *)
  carry SHU MUd WMd ltac:(clear -SPR CEIL LO ALO1 AHI MSB SG1 SG2 SG3 SG4 SG5 SG7 NBND NBNDa NBNDb SBND SBNDa SBNDb N1 R1; dlia).
  carry SHT MUd WMd ltac:(clear -SPR CEIL LO ALO1 AHI MSB SG1 SG2 SG3 SG4 SG5 SG7 NBND NBNDa NBNDb SBND SBNDa SBNDb N1 R1; dlia).
  clear MUd WMd.
  zstep. zstep. zstep.                                           (* [comment removed for export] *)
  rewrite Z.lor_0_l. rewrite (Z.mod_small x 4294967296) by lia.
  step.                                                          (* [comment removed for export] *)
  step. if_lit.                                                  (* [comment removed for export] *)
  (* [comment removed for export] *)
  eapply evtF_cut.
  { eapply (gaas_sec_spec RNG).
    all: try lazymatch goal with
         | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
         | |- rw_cells _ _ _ _ => first [exact I32 | exact I64 | exact HDRP]
         | |- rng_aimg _ => exact RIMG
         | |- rng _ _ _ => eapply rng_sub'; [exact RA|]; clear -MSB; lia
         | |- _ \/ _ => unboxed DJSB
         | |- _ => atop_facts; clear -AAL ALO AHI N NSE RSR MSR MSE MSB SB0 SBH ALO1; lia
         end.
    all: match goal with |- ?G => idtac "REM-GAAS" G end. }
  cbv beta. intros msG ->.
  setreg 8 (Z_to_bv 64 (ms - 4096)) ltac:(f_equal; clear -MSE; lia).
  (* [comment removed for export] *)
  zstep. zstep.                                                  (* [comment removed for export] *)
  setreg 22 (Z_to_bv 64 (a + 6144 + 8 * granules n)) ltac:(f_equal; change 18446744073709551608 with (2^64 - 2^3); rewrite land_align_down by (clear -ALO AHI N NSE RSR MSR ALO1; lia); change (2^3) with 8; rewrite SG9; clear -N AAL; Z.div_mod_to_equations; lia).
  zstep. step. step.                                             (* [comment removed for export] *)
  setreg 11 (Z_to_bv 64 2048) ltac:(f_equal; clear; lia).
  rewrite SG1 in SHL.
  step. call_sp (poison_shadow_spec_k RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a + 4096) 2048 256 250 lo (repeat (Z_to_bv 8 0) 256)).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => assumption | |- _ /\ _ => split end)
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => rewrite SG1; exact SHL
       | |- shlen _ = _ => reflexivity
       end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- rng _ _ _ => first [solve_rng | rewrite SG1; eapply rng_sub'; [exact RSA|]; clear -SG7 SG5; lia]
       | |- _ => atop_facts; clear -SPR CEIL LO AAL ALO AHI MSB N ALO1; first [lia | Z.div_mod_to_equations; lia]
       end.
  all: try (eapply ablk_sub; [exact ALO | clear -SG5 SG9 N; Z.div_mod_to_equations; lia | clear -MSE NSE RSR MSB SG5 SG7 SG9 N; first [lia | Z.div_mod_to_equations; lia]]).   (* [comment removed for export] *)
  all: match goal with |- evtF _ _ _ _ => idtac | |- ?G => idtac "REM-P1" G end.
  rename POST into ST.
  lazymatch goal with H : rw_cells _ _ (shad _) [CB _ (repeat _ _)] |- _ => rename H into SHL' end.
  rewrite SG1 in SHL'.
  (* [comment removed for export] *)
  zstep. zstep.                                                  (* [comment removed for export] *)
  setreg 11 (Z_to_bv 64 (ms - 6144 - 8 * granules n)) ltac:(f_equal; clear -SG7 MSB SG5; Z.div_mod_to_equations; lia).
  step. step.                                                    (* [comment removed for export] *)
  assert (SGX : shad (a + 6144 + 8 * granules n) = shad a + 768 + granules n) by (rewrite !shad_div; clear -AAL SG9 N; Z.div_mod_to_equations; lia).
  assert (SLX : shlen (ms - 6144 - 8 * granules n) = ms / 8 - 768 - granules n) by (rewrite shlen_div; clear -MSM SG7; Z.div_mod_to_equations; lia).
  rewrite SG2 in SHU. rewrite SG2 in SHT.
  (* [comment removed for export] *)
  unbox SHP.
  destruct (Z.eqb_spec (n mod 8) 0) as [M0|M0].
  1: clear SHP.
  2: specialize (SHP M0); rewrite SG2 in SHP; box SHP; carry SHP MUq WMq ltac:(clear -SPR CEIL LO ALO AHI MSB SG3 SG4 SG5 SG7 SHN SHS ALO1 ASD ASDa ASDb NBND NBNDa NBNDb SBND SBNDa SBNDb N0 R0; dlia);
     assert (GLT : shlen (n - n mod 8) + 1 = granules n) by (rewrite SG8, SG9; clear -M0 N; Z.div_mod_to_equations; lia).
  all: clear MUq WMq.
  all: step; call_sp (poison_shadow_spec_k RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                        (a + 6144 + 8 * granules n) (ms - 6144 - 8 * granules n) (ms / 8 - 768 - granules n) 250 lo junkT).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => assumption | |- _ /\ _ => split end)
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => rewrite SGX; exact SHT
       | |- shlen _ = _ => exact SLX
       end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- rng _ _ _ => first [solve_rng | rewrite SGX; eapply rng_sub'; [exact RSA|]; clear -SG7 SG5; lia]
       | |- _ => atop_facts; clear -SPR CEIL LO AAL ALO AHI MSB MSM SG5 SG7 N ALO1; first [lia | Z.div_mod_to_equations; lia]
       end.
  all: try (eapply ablk_sub; [exact ALO | clear -SG5 SG9 N; Z.div_mod_to_equations; lia | clear -MSE NSE RSR MSB SG5 SG7 SG9 N; first [lia | Z.div_mod_to_equations; lia]]).   (* [comment removed for export] *)
  all: match goal with |- evtF _ _ _ _ => idtac | |- ?G => idtac "REM-P2" G end.
  all: rename POST into ST.
  all: lazymatch goal with H : rw_cells _ _ (shad _) [CB _ (repeat _ _)] |- _ => rename H into SHT' end.
  all: rewrite SGX in SHT'.
  (* [comment removed for export] *)
  all: step; zstep; zstep.                                       (* [comment removed for export] *)
  all: rewrite (land_align8_48 n) by (clear -N; lia).
  all: step; if_cases K4; [zify_cond K4; exfalso; clear -K4 NB N; Z.div_mod_to_equations; lia| clear K4].   (* [comment removed for export] *)
  all: step; step; step.                                         (* [comment removed for export] *)
  all: step.                                                     (* [comment removed for export] *)
  all: apply evtF_done.
  all: destruct (Z_lt_le_dec (shlen (n - n mod 8)) 65536) as [SM|BG].
  (* [comment removed for export] *)
  1,3: rewrite (poison0_small R (a + 6144) (n - n mod 8) k) by (first [clear -AAL; Z.div_mod_to_equations; lia | rewrite SG8 in SM; clear -SM N; Z.div_mod_to_equations; lia]).
  1,2: iprefix.
  1,2: call_sp (poison_shadow_spec_k RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                 (a + 6144) (n - n mod 8) (shlen (n - n mod 8)) 0 lo (repeat (Z_to_bv 8 0) (Z.to_nat (shlen (n - n mod 8))))).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- implS _ _ _ _ _ => idtac
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => assumption | |- _ /\ _ => split end)
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => rewrite SG2; exact SHU
       | |- shlen _ = _ => reflexivity
       | |- _ = 0 -> _ => intros _; exact SM
       end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- implS _ _ _ _ _ => idtac
       | |- rng _ _ _ => first [solve_rng | rewrite SG2; eapply rng_sub'; [exact RSA|]; clear -SG7 SG5; lia]
       | |- _ => atop_facts; clear -SPR CEIL LO AAL ALO AHI MSB MSM MSR NSE RSR SG5 SG7 N NB ALO1; first [lia | Z.div_mod_to_equations; lia]
       end.
  all: try (eapply ablk_sub; [exact ALO | clear -SG5 SG9 N; Z.div_mod_to_equations; lia | clear -MSE NSE RSR MSB SG5 SG7 SG9 N; first [lia | Z.div_mod_to_equations; lia]]).   (* [comment removed for export] *)
  all: match goal with |- evtF _ _ _ _ => idtac | |- implS _ _ _ _ _ => idtac | |- ?G => idtac "REM-P3m" G end.
  1,2: rename POST into ST.
  1,2: lazymatch goal with H : rw_cells _ _ (shad _) [CB _ (repeat _ _)] |- _ => rename H into SHU' end.
  1,2: rewrite SG2 in SHU'.
  1,2: pose proof (fp_le_refl RNG) as FPLE.
  1,2: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (PMC' : premap_cells mm) end.
  1,3: eapply premap_cells_frame2; [unboxed PMC| exact MU| exact WM|]; unfold wpiece_ok;
       repeat (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI; clear -SPR CEIL LO SG3 SHN SHS ALO ALO1 ASD ASDa ASDb NBND NBNDa NBNDb SBND SBNDa SBNDb N0 R0; lia|]); apply Forall_nil.
  (* [comment removed for export] *)
  3,4: eapply (PR R k Q RNG) with (lo := lo).
  all: try lazymatch goal with |- evtF _ _ _ _ => idtac | |- implS _ _ _ _ _ => idtac | |- forall RNG' m', _ => idtac
                            | |- _ => rewrite !(unsigned_lit (bv_unsigned sp + -128)) by (clear -SPR CEIL LO; lia) end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- implS _ _ _ _ _ => idtac
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => assumption | |- _ /\ _ => split end)
       | |- premap_cells _ => eapply premap_cells_frame2; [unboxed PMC| exact MU| exact WM|]; unfold wpiece_ok;
                              repeat (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI; clear -SPR CEIL LO SG3 SHN SHS ALO ALO1 ASD ASDa ASDb NBND NBNDa NBNDb SBND SBNDa SBNDb N0 R0; lia|]); apply Forall_nil
       | |- forall i, _ -> _ = None => eapply arelro_frame2; [exact RELRO| exact MU|]; unfold wpiece_ok;
                              repeat (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI; clear -SPR CEIL LO SG3 SHN SHS ALO ALO1 ASD ASDa ASDb NBND NBNDa NBNDb SBND SBNDa SBNDb N0 R0; lia|]); apply Forall_nil
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => rewrite SG2; exact SHU
       | |- _ <= shlen _ => exact BG
       | |- forall RNG' m', _ => idtac
       end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- implS _ _ _ _ _ => idtac
       | |- forall RNG' m', _ => idtac
       | |- rng _ _ _ => first [solve_rng | rewrite SG2; eapply rng_sub'; [exact RSA|]; clear -SG7 SG5; lia]
       | |- _ => unfold PZR_STACK; clear -SPR CEIL LO AAL ALO AHI MSB MSM MSR NSE RSR SG5 SG7 N NB ALO1; first [lia | Z.div_mod_to_equations; lia]
       end.
  all: try (eapply ablk_sub; [exact ALO | clear -SG5 SG9 N; Z.div_mod_to_equations; lia | clear -MSE NSE RSR MSB SG5 SG7 SG9 N; first [lia | Z.div_mod_to_equations; lia]]).   (* [comment removed for export] *)
  all: match goal with |- evtF _ _ _ _ => idtac | |- forall RNG' m', _ => idtac | |- ?G => idtac "REM-P3r" G end.
  3,4: intros RNG' mR t0r t1r t2r a0r a1r a2r a3r a4r a5r a6r a7r t3r t4r t5r t6r PRP;
       destruct PRP as (FPLE & FBW & MUr & WMr & MIr & STr & SHU' & RSU & PCr & PMC'); rewrite SG2 in SHU'; rewrite SG2 in RSU;
       rewrite (unsigned_lit (bv_unsigned sp + -128)) in MUr by (clear -SPR CEIL LO; lia);
       rewrite (unsigned_lit (bv_unsigned sp + -128)) in STr by (clear -SPR CEIL LO; lia);
       rewrite SG2 in MUr; unfold PZR_STACK in MUr, STr; iprefix.
  (* [comment removed for export] *)
  3,4: lazymatch type of MU with munch ?W ?m0 ?m3 => lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         assert (MU2 : munch W m0 mm) by (eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MUr]; unfold sub_fp; cbn [outside]; intros q Hq; clear -Hq SPR SG5 SG7; lia]);
         assert (WM2 : wmono asegs m0 mm) by (eapply wmono_trans; [exact WM| exact WMr]);
         clear MU WM; rename MU2 into MU; rename WM2 into WM end end.
  3,4: lazymatch type of MUp with munch ?W ?m0 ?m3 => lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         assert (MUp2 : munch W m0 mm) by (eapply munch_trans; [exact MUp| eapply munch_weaken; [| exact MUr]; unfold sub_fp; cbn [outside]; intros q Hq; clear -Hq SPR SG5 SG7; lia]);
         assert (WMp2 : wmono asegs m0 mm) by (eapply wmono_trans; [exact WMp| exact WMr]);
         clear MUp WMp; rename MUp2 into MUp; rename WMp2 into WMp end end.
  3,4: xport HDR MUr WMr ltac:(clear -SPR CEIL LO ALO AHI MSB SG3 SG4 SG5 SG7 ALO1 ASD ASDa ASDb; dlia).
  3,4: xport SHL' MUr WMr ltac:(clear -SPR CEIL LO ALO AHI MSB SG3 SG4 SG5 SG7 ALO1 ASD ASDa ASDb; dlia).
  3,4: xport SHT' MUr WMr ltac:(clear -SPR CEIL LO ALO AHI MSB SG3 SG4 SG5 SG6 SG7 ALO1 ASD ASDa ASDb; dlia).
  3,4: xport PP MUr WMr ltac:(clear -SPR CEIL LO SG3; lia).
  4: xport SHP MUr WMr ltac:(clear -SPR CEIL LO ALO AHI MSB SG3 SG4 SG5 SG7 GLT ALO1 ASD ASDa ASDb; dlia).
  3,4: destruct PCr as (PC1' & PC2' & PC3' & PC4' & PC5' & PC6' & PC7').
  (* [comment removed for export] *)
  all: replace (ret_pc (Z_to_bv 64 0x3d64c)) with (Z_to_bv 64 0x3d64c : word) by (symmetry; apply ret_pc_even; [clear; lia|reflexivity]).
  3,4: clear MUr WMr.
  3,4: pose proof (rng_fp_le _ _ _ _ FPLE RIMG) as RIMGq.   (* [comment removed for export] *)
  all: first [ lazymatch goal with H : _ mod 8 <> 0 |- _ => fail | _ => idtac end;
               call (partial_specG _ n (a + 6144) (shad a + 768 + shlen (n - n mod 8)) 0 (Z_to_bv 8 0))
             | call (partial_specG _ n (a + 6144) (shad a + 768 + shlen (n - n mod 8)) 1 (Z_to_bv 8 0)) ].
  all: try clear RIMGq.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- mem_inv _ _ => assumption
       | |- _ = shad _ + _ => rewrite SG2; reflexivity
       | |- _ = (if _ then _ else _) => first [rewrite (proj2 (Z.eqb_eq _ _) M0); reflexivity | rewrite (proj2 (Z.eqb_neq _ _) M0); reflexivity]
       | |- rw_cells _ _ 0xd0168 _ => assumption
       | |- rw_cells _ _ 0xd8978 _ => assumption
       | |- rw_cells _ _ 0xd9660 _ => assumption
       | |- rw_cells _ _ 0xd81dc _ => assumption
       | |- rw_cells _ _ 0xd61cd _ => assumption
       | |- rng_aimg _ => first [exact RIMG | unfold rng_aimg; eapply rng_fp_le; [exact FPLE| exact RIMG]]
       | |- ~ _ -> rng _ _ _ => intros _; first [ eapply rng_sub'; [exact RSA|]; clear -SG5 SG7; lia
                                            | eapply rng_sub'; [eapply rng_fp_le; [eassumption| exact RSA]|]; clear -SG5 SG7; lia ]
       | |- ~ _ -> rw_cells _ _ _ _ => first [intros _; assumption | intros NE; exfalso; clear -NE M0; lia]
       | |- _ => atop_facts; clear -SPR CEIL LO AAL ALO AHI MSB MSR NSE RSR N NB SG5 SG7 ALO1; first [lia | Z.div_mod_to_equations; lia]
       end.
  all: try (eapply ablk_sub; [exact ALO | clear -SG5 SG9 N; Z.div_mod_to_equations; lia | clear -MSE NSE RSR MSB SG5 SG7 SG9 N; first [lia | Z.div_mod_to_equations; lia]]).   (* [comment removed for export] *)
  all: match goal with |- evtF _ _ _ _ => idtac | |- ?G => idtac "REM-PART" G end.
  (* [comment removed for export] *)
  all: try lazymatch goal with H : _ -> rw_cells _ _ _ [C1 (Z_to_bv 8 (_ mod 8))] |- _ => rename H into SHPf end.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (DEPF : ADEPOT DI L mm) by
         (eapply (adi_frame DI); [exact DEP2 | exact MUp | exact WMp |];
          repeat (apply Forall_cons; [cbn [fst snd]; intros q Hq; pose proof DJN as X1; unbox X1; pose proof DJS as X2; unbox X2;
                                     clear -Hq X1 X2 SPR CEIL LO SHN SHS N1 R1 SG3 SG4 SG5 SG7 ALO AHI MSB ALO1 ASD ASDa ASDb NBND NBNDa NBNDb SBND SBNDa SBNDb N0 R0; lia|]); apply Forall_nil) end.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (PCF : poison_cells mm) by
         (unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => assumption | |- _ /\ _ => split end)) end.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (PMF : premap_cells mm) by
         (first [ assumption
                | eapply premap_cells_frame2; [unboxed PMC| exact MU| exact WM|]; unfold wpiece_ok;
                  repeat (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI; clear -SPR CEIL LO SG3 SHN SHS ALO ALO1 ASD ASDa ASDb NBND NBNDa NBNDb SBND SBNDa SBNDb N0 R0; lia|]); apply Forall_nil ]) end.
  all: apply evtF_done; eapply KONT; [| exact IDR].
  all: unfold allocBC_postS; cbv zeta.
  all: lazymatch goal with |- exists id, _ => exists x end; do 17 eexists.
  all: split; [reflexivity|].
  all: split; [exact FPLE|].
  all: split; [exact MU|]. all: split; [exact WM|]. all: split; [assumption|]. all: split; [assumption|]. all: split; [exact IDR|].
  all: split; [exact HDR|].
  all: split; [unfold fill_at; exact SHL'|].
  all: split; [rewrite SG2; exact SHU'|].
  all: split; [rewrite SG2; first [exact SHPf | intros NE; exfalso; clear -NE M0; lia]|].
  all: split; [unfold fill_at; rewrite SG2; exact SHT'|].
  all: split; [exact DEPF| split; [exact PCF| exact PMF]].
Qed.
End WithDepot.
End CANSEC1.
