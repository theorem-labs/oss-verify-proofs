(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode SysStep InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanCtrlProps AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg AProto ABase ABytes AKit AKit2. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AModelFacts APrimFacts. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import ASecFacts ADepot_iface ARep ARepFrame F_ammap F_apoison F_apoison0 APoisonR_iface F_aalloc2 F_aalloc2g.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import LiaTier0U.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_aalloc2s () := KReplay.lz_vm "#$ebC99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4LibA5ExecF9footprintI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z00!wNz3Lib4Step8rw_cellsC:!x_yUnpW5BothW4BImg5bsegs!x=>Z!wp/!vR24list02I!v2}5Cells4cell00K!t6~!t6-1C!{f@7Z_to_bv!v4B!z$35Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!wT@1!y/~!y/&5ABase4ablk!ty<3add!sC<2le!|6~8RunConst4ATOP!w,83and!~$/!wH/or!}||!#6L,3rng!wp~!wp08ablk_lin!t?~!t?07AIMG_HI!y4=pow!w&~!w&&4evtFI!#8p9?!s<2>Riscv!sE+=machine_state!#7~~b6MState2MS!t3~5Frame3mkR!w[=mul!sC=div!yU~!yU09AINSTANCEK!#<|B2!vQz6Common8PropExec7seg_romI!#7{@0!z+K<MemImageType7Segment00C!t,;3app!#8e<of_natC!#;E~ells:cells_size!xy~!xy&6ABytes<!#@~&_app!x[~mon7RunDraw:atop_rangeI4!w9&9micromega:ZM!s1';!wN%!tW$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!{'=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op201K!uqA1!vX<8B!uJ&C!y%@CZ!sT$Checker_soundK!#Co:!#K3<4bool!#M\-!sF81!tZA=!tZ0C!z?<4findC!ts78eq_ind_r!#=B~!#=B$=evtF_step_acc!#O=H9bvmap_setK!#QHC!#I'AD!#I'%_obligation_1K!tTH4tree02!sSO1!#:vC!y1>pro!#F:4!#8x,nat!yP?!se$!tO=!se$2!sEA1C!#B2Zemory_access!#BwY>!#Bw&resul!#<aM!t[3!tT%_report!#Ii~bA5StepF<lift!u,&F!vaZCinterp_eff!ve&es!|;A3Sem4exec!z_A5Instr5instr06!sRHmsize04K!tMEcor!{[$!x_h!sn[!x_21!#Dh~!#Dh,6v_addi!#4,@9bv_signedI!vlJ0!}:[ov_read_bytes!tdA:bv_extract!#`^?!~nL6BvBase@le!tM%_to_word!tUA6b!va$!ugZ@range_meets_vvar!zEj3!snj2!#I,~Cells6c!xZ%!t6}3Mem3le8!t1~3Mem8load_u64!#e;~Step@!#K;'!|9$!#Mq~!#Mq%7cell!t7~!t7+5csize!wo~3Mem2wa!~1A;bv_un!#5H$!x;~!x;$D!t7'_!#Cj&!#3S=!#C41sext!#8v~!#8v,9b_add!t?$!#8$Y!#Gc&!#>S$!#@]~StepF9stepF_gen!u#Z:fetch_word!#LWA2!t0Z8is_ecallI!#A2L0!y1BDecodeC:d!s-$_any!u3,5Lists7ListDef6Forall!#80{!#MT,6acc_in!xc~!xc&=rng_acc_litZ'!#R873and01!#P^75proj1!#bB<leb!#]{<leb_le!w3C1!#I>~!#I>%sf_!#Qd'!#G|M5!sRG;branch_cond05!#4UH6bv_ltu!#6G}8!uo$ast8sf_cong1!t;~!t;+<sf_!v,&pc!z&84True!z':6!#Wc$!z+>tb!u<~7ZBridgeBinr64!#;4'_lit!tD~!tD'6zr_litK!#cFL2!#_$C5Psatz06!sOK2!tLN1!#dl?3!sD@1!#dlE8!sJF5!sJF3!#bFH!sMJ5!#c_D7!#|3=t!#6'=tb_ltI!#6'A0!}|~!}|+?sf_install_load!tB~!tB0load8_direct!tB~!tB+=sf_addr_ztobv!#d~;trans!t^~!t^+6!t^$4!t9~!t9+7sf_refl!#<j~!#<j$Aeff_fp!xK$_intro!#\mD3eff!#>V~!#>V&;sf_acc_conv!#>UM8!sRHaluop01!#=z~!#=z2T!#b7D5alu64!$3V?3!u%z!#MV28alu!#_P$!t>~!t>-5v_a!#?D=4land!xHN:!u,~!u,/7!vE$!tiJ!z_%:!#F6S2!$$V;4negb!#FTLeqb!zCE2w!$;8<3eq!#Ck~!#Ck&9zr_land_l!#ve'4Bool!s'$=negb_true_iff!#8g73no!#=c<7eqb_neq!s`89False!#Fg?7div_mo!sG==mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#DWM3!#ETJ4!#B:=3Pol!#DeG7!#C#D5!$>D75!w]$!$Bi=3su!zW~!zW+>zb!zW%mask_l!#5r~!#5r0sub!#5TM2!#5T~!#5T2subC3!#b|$7tactics<f_equal_help!xbE4!#CF~!#CF01!#:m~!#:m1d!#eb~4!uN$!#eb6!$,5{!#;B8!u\~!$Bj'6w0_lit!$;+~!$;+$7F_ammap>!~C$align4096!#=tM3!#J?~!#J?-btgt!#HS~!$\T%evtF_done!#R{@ge!z3~!z3/6v_slli!t\=shiftl!#6'M!$]KI4z!#n{~!#n{08alu!u]$!z7N9!#E,S6!#B;5>negb_f!#A;$ff!$:D59SatDivModCZ_mod_nonneg!s,&!{d~9LiaTuning9zify!zS$!#?ZE6".
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::= lia3_u.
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
  exists k, 0 <= k <= 1 /\ 6811648 <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof. intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma sclr_int : forall a n, sclr a n -> 0 <= a -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof. intros a n H G1 G2. unfold sclr, KLS in H. destruct H; [exists 0 | exists 1]; lia. Qed.
Local Lemma iclr_int : forall a n, iclr a n -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ 4096 <= a /\ a + n <= 65536 + k * 18446744073709551616 /\ 6811648 * k <= a.
Proof. intros a n H G2. unfold iclr, AIMG_LO, AIMG_HI in H. destruct H as [? [?|?]]; [exists 0 | exists 1]; lia. Qed.
(* [comment removed for export] *)
Local Lemma ablk_shad_int : forall a ms, ablk a (a + ms) -> a mod 8 = 0 -> 0 <= ms ->
  exists k, 0 <= k <= 1 /\ a + ms <= shad a + k * 18446744073709551616 /\ shad a + ms / 8 + 8 <= a + (1 - k) * 18446744073709551616
            /\ 2148302336 <= shad a /\ shad a + ms / 8 <= 17594333495296.
Proof.
  intros a ms H A8 M0. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. rewrite !Shadow.shad_div. unfold AsanEmbed.ASHOFF.
  destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; Z.div_mod_to_equations; lia.
Qed.
Lemma gaas_sec_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (a SB ms needed idx : Z),
  rw_cells bsegs m 0xd6538 [C8 (Z_to_bv 64 SB)] ->                         (* [comment removed for export] *)
  rw_cells bsegs m 0xd6558 [C8 (Z_to_bv 64 4096)] ->                       (* [comment removed for export] *)
  rw_cells bsegs m a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 needed); C8 (Z_to_bv 64 idx)] ->   (* [comment removed for export] *)
  a mod 4096 = 0 -> ablk a (a + ms) -> a + ms <= ATOP -> 0 <= needed <= ms -> 8192 <= ms -> 0 <= SB -> SB + 137438953472 <= ATOP ->
  (a + ms <= SB \/ SB + 137438953472 <= a) ->
  rng_aimg RNG -> rng RNG a 32 ->
  evtF bsegs RNG (fun ms' =>
      ms' = MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 ((needed + 4095) / 4096 * 4096)) s1
                    (Z_to_bv 64 4096) (Z_to_bv 64 (needed + 4095)) (Z_to_bv 64 needed) a3 a4 a5 a6 a7
                    (Z_to_bv 64 (a + 4096)) s3 s4 s5 (Z_to_bv 64 AINSTANCE) s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0x3d5c4) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (a + 4096)) s3 s4 s5 (Z_to_bv 64 AINSTANCE) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x3d534) fc None m (seg_rom bsegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_F_aalloc2s ()) [] "#/3<p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000g001\S10g002?S11g002]S12Q!s%1g003BS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%vg003gQ!tn$4SS1;!te$!t]&<O1S1=Q1:O2S1>Q10Q11Q!td%?O1S1@!sf%58S1A!sD'5!sa%BO1pB1000S1Cg005ZS1DQ!s%-g0068S1Eg007aS1Ff5g009NS1G!v<-;!s%'!s5+2!s51;!s>1!u,&HO1S1IO1!s$3S1JO1S1K!s<3Lg009lS1Mg00:LS1Ng00<4S1Og00=\S1PQ19f3O2O1S1Qg00>BS1RQ1NO1O3O4Q1EQ1Ff6Q!u16!s/%J!tW5SQ1MQ1NQ1OQ!t,$!sc1!s%+8!sV'T!s/'UO1S1VO2S1WO1S1XQ!tX+S1Y!t[+7f6!t/2f6O2O1!s;34!s;/Q!sD32!sD%!ua+!s$%4g00>bS1Z!x4%?<S1[f7Q1VO2g00?\S1\O3g00@:p,2rcf8g00AgS1]f8!tS$3g00BDS1^Q1]f9f7!s]$B`S1_!sV$O1!s7$DIS1`Q1^Q1\f7O2Q1^f7f8O2!s1$!vL'!v'$aO1S1bf9!s@&\f;!s0&]f<!vu:!s%Ya!wJ'c!x>3!s$?S1dO2Q!uS2dS1e!tr&>f<O2f=!u&+=Q1dO2f>O2!sQ$E>S1ff`!u?$cO1S1g!uJL;!|O1!s/+!|,$h!u0E!s$%S1iO3Q1ffaf@!tI$!~]$j!x5$Fd!xQ%AQ1]fAf?O2S1kf8O4Q!x&$g00HUS1lfAO2Q!x<+!s3-k!v6/!uv%!s;$GQ!#5[$m!uy$JES1n!ul'!~A&o!s6$!uU+<O1S1p!u%&2S1qO2!s$%!t8'lfB!tR/!s3-]fBf@O2S1r!t[7rQ1mO2Q!sw'g00JbS1sQ1Ffdg00LIS1tQ1ZQ1tf0g00MPS1ug00O5S1vfdfcfbfaf`f_f^!|b%g00PZS1wg00Q7S1x!vW$!uB1!s%;!up&yO1S1z!wl5{O1S1|O2S1}!}B$!s'$O2f\Q1W!#3j&}O2!~9&AO2fXfWfVfUfT!sE']fD!s\'SfRfQ!u%+QTO2S1~fPfOfNfMfLfKfJfIfHOOfG!#4o3;!zB7!#7e1!u7$S20!u6+2!s'$2!uN423O2S24fFg00SFS25Q1:O1S26fEg00ShS27Q1FO1O7O3i203ms'pB0120Q1uQ1v!wH/f]f\f[fZfY!uq,fS!us,C!us'RfQfPQ1~!ud3fGOOfF!uf:!u]+2Q!uB%!#7b&29!uG-2S2:fEQ26fDQ!u0,4f0!zd&D!zd/E!zd/EfCO2S2;!zd62;!zd1!sh,F!sh/FfDO2S2<!sh7<!sh/Q!{G%hQ!{B,!vl&hfgfffe!{@%!v#'wQ!{-%EQ!z>$2=!z>0`!z>,2=!z>+EO2!wS,!wI,H!s\'!we$Q1~fT!zI%!z9,OOfKQ24fJQ26fI!vc-3!xf0!tv-!xn9!tC,G!tC'!{s&~!tA3fKOOfJQ2:fIQ26fH!x$6\fH!w1/IfGO2S2>!w17>!w11!sY'JfHO2S2?!sY7?!sY,!wb&l!wb5lfkfjfi!wj%!wb3I!wb&@!wb0d!wb-@!wb+IO2!vO,!vE,L!s\'!va$Q1~!|T/!vO%OOfOQ24fNQ26fM!wb<!tv-!wj9!tC,K!tC'!y?&~!tA3fOOOfNQ2:fMQ26fL!wb6]fLfJO2!#8,6]fMfKO2!v},fG!#Ax%OfN!#AE2NO2O1S2A!s>3LO2S2BO1S2C!sA3K!#BS6J!#B5;UWS2Dg00V7S2EO1Q1CQ1DQ2D!sP$!s-+1`Q1Ef4f3f2g00W6S2FQ1Nf1f0!#Ee$!sE$5!sG%O4!s3&Q1]f3g00WSS2Gg00X3S2Hf!#6n$2f1O4O2!#H~%2I!t0/f1!si%4f3Q1]f2Q2GQ2Hf!#4|%f0O4O2!t>+Q!tX%2f1O3O4S2J!sy%Q2J!sy&6!sN%!sy%6f5Q1]f4!sy&3!sy&2!tZ,g00Y_!tV'f0O5f1n20010!s#$12!s-%0i213cs2!yz$1i223cs1!s3$2i231A!s1$3i241m!s1$4i254segs!s4$5S2KQ2DQ!w7>2IpB1121!s+$2!s+$3!s+$4!s+$5S2Lf0Q1F!#9,$!x[1PO2S2MO1S2!yf'2A!xj/S2O!sY3M!y~%!sq'2C!sV1Qf1O6!vn%!tB'2O!#Ip'QQ1]fP!vq%Q2O!vr%Q2Q!wn%!s['Rf!#Ic3Q!tD%R!s>3O!zl3S2S!t<+RQ1]fQ!t<'S!t<&!u^,!s/%P!{S04!#4q%s!#4q4sfrfqfpfofnfm!#4q2P!#4q%T!#4q/k!#4q,TO2Q2M!#3]+!#3M+S!sU'bfaf`!s>'!#Nn7!#P+22UO2S2V!#974OOfVQ24fUQ26fT!#5C;!uH-!#7I0!#<52]fR!tt'af`f_Q2V!#@B4OOfUQ2:fTQ26fS!#5C2!wZ$Tf!#Pk2fS!xJ%W!wW'R!wW3!s_$UQ1]fT!x;&!sh2T!sh%X!s>3R!y41S2YO3!xt1!yg'2N!tC22KQ!|F'WQ1]fV!wW$6O1S2ZO2S2[!s_'W!t-/\Q2Y!{g1WQ2[Q2\!u=+WQ1]!s9$!zS%\!{i'Y!{i1XQ1]fWQ!t:%]!t:'!#SV-2^!sz+X!sz$]!sz'^!sz'\!{4+y!{45yfxfwfvfuftfs!{43V!{4&_!{40q!{4-_!#=#'VO2S2`!yV,!yH,Y!s_'!#>3$2V!#<>4OOf\Q24f[Q26fZ!ze<!ty-!zq9!tC,X!tC'!{'$Q2V!#=Y4OOf[Q2:fZQ26fY!ze8Z!u6%2Z!yA+1OQ2`!yd1a!wH+[!#=F%Z!sX%!zc8W!#4Y1!wk&aO4g00[US2b!#>?%!#BT&!#Usj!#Nq:!sA/{!#3V&!#V<O!s$9!#@Y-S2d!uB$!s8'!uL~!uL&;Q!u:7S2eO1!s$QS2fO2O2S2gQ1DQ1Rg00]FS2h!#<i$2hO1g00^2S2iQ1Df!ub$jg00^PS2kQ1D!sE%nS2lg00_RS2m!s;'`=S2ng00`\S2oQ2og00a<S2pg00a\S2q!#]P$bGS2r!s1&jS2s!tS$3O2S2tg00cMS2u!s9$!vn%h!u$%v!#]X%d0S2wQ!sf$!s+'tQ!sW%2ZO2O3S2x!s6&1m!s6%y!zF$dWS2zO7g00e7Q!u%&Q2pO2S2{g00eYf0f2g00fKS2|g00feS2}g00gES2~O2S30Q1ZQ!s9%ef0f2O2Q2~O3dg00hQ!t>$\!#B^%31i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#As$9!sr$Z!s+$]f0Q2vO2!};&0!#65$3!#G_$S33O!#AF$9f0f]O1i2:7__arith!s~$:i2;1H!s1$;!sx,[!sx/[!~g&m!v}&i0S34!sO%Q1]f\!sE,!s;$!~q$^f0!~`3Y!~`24i2<1z!uE$<f1!sp&vO2S35f0O6!so&]Q35!sp3X!sp3Q!#3D+!zn'Q!zi/Q2jQ!zU&Q2l!xH,nQ!zA$Q2pQ!z7$Q2xQ2wQ2xO4Q2zO7Q2{Q31!wg%!w[%!wR%!wJ332Q32!w--_O!s[%:!vv3]!vJ&!s0$!#5}6]O2S36O1S37!sA3[!#Ka31O1!z|$38eQ38g00iNQ1Fp+01@!#;83!s<$f~f}f|f{fzfy!#;;2\!#;;$39!#;;-S3:fw!#;>+39O2S3;!t_&\O2S3<!#:2+!#9|+_!se+=!#:G$Q2V!#B=4OOfbQ24faQ26f`!#;D;!u&-!#;P8!tF,^!tF+>!#;e$Q2V!#C[4OOS3?faQ2:f`Q26f_!tI,S3@Q1ug00k>S3AQ1=!#pS$knS3B!s4$!#3v$<O1S3CO1S3Dg00lQS3E!sD-!#_81!#oz77O1S3F!#6k'3G!#6~33H!xL'IQ36g00mDS3JQ1:Q!s+@g00n1!#_n$3Kg00n^S3LQ1:fbO2Q3KO4Q!s5%pO2S3M!s8/xO2S3N!sr'K!s<&j!s]&S3O!sP+!y>$P!tJ1!sV'm!sV+Q!s8&tO2S3R!sN3f!sN+SO4S3T!t'+~O2S3U!uU7!sa'n!sa+V!s8&vO2S3W!sN3h!sN+X!t++zO2S3Y!s~9k!sV+Z!s8&rO2S3[!sN3d!sN+\O4O4O4S3]Q26!w^=!s_'o!s_+^!s8&wO2S3_!sN3i!sN+`!u/+{O2S3a!s~9l!sV+b!s8&sO2S3c!sN3e!sN+d!u,%e!s?&}O2S3f!u1>Q3>!sb+g!s[&uO2S3h!t23g!sN+i!u2+yO2S3j!t#92V!sW+k!sU&qO2S3l!t#3c!sN+mO4S3n!wA%O5fa!~^'!#PA029O1S3o!|^,!{X$q!~Q6rQ1Mg00o@S3s!|P%o`S3!zu$ug010?S3v!tY$t!t8'LO2S3wg010_S3xQ!s%7g011>S3y!tJ%zO1S3{O1S3|O1S3}O1S3~!sA$40O4S41Q1Rg011]S42O1O3S43Q2|Q1A!~$%44Q26O2Q34g012bS45g013jS46Q1t!sm%7g0151!uM'g016`Q1Fg017k!v>-4O1S48O2S49g018RS4:g019>S4;Q2~Q3IQ!#5>/pO1S4<O1S4=Q!#59'3G!#4G$!sQ$1Q1hO1S4>Q1jQ3EQ!s/$O2O3S4?O5S4@g019jS4AQ!#6q-O5O3f_O3O2S4BQ47Q1ZQ47f0g01:SS4CQ!uO&g01;[S4DQ1tQ1uQ!#78&Q3I!#9y%^O2S4E!}0=!s+%mQ3l!#5@%jQ3ZO4S4FQ!{V,VQ3hQ3iO4S4G!zr'p+01@O2S4HQ3eO4S4I!~@C!#6J$S4JQ3NQ!#6'$PQ3TO4S4KQ!#5#?Q3=!{B'4LQ3WQ!#4^$!#4T'kQ3[Q3\O4S4M!#3w%4NO5fbQ3q!#<'3Q43!vv%O!#<5%4Q34!{<$1<bS4PQ2Vg01>PS4QQ4>Q4?O2S4RO2Q1:!wL%Q45Q46Q3sg01?8S4SQ1CO2S4TO1S4U!ws$AQ2DQ1BO1S4V!sU$UO1S4Wg01?aS4XQ1Ff`f0Q!{A%YQ4CQ4UQ4DQ4TQ3vQ!sx$Q4A!x=/g01@fS4ZQ19g01AOS4[!s1&mS4\f0O1O4S4]!xWC\!vH$K!v\&bO4!w?-^!vx'S4^!xT/AO2S4_Q4KO4!xQC!y[%S4`!y^'Q3fQ!yJ$4H!xN?!#@-'`!#@-&4a!x`&Q3_Q!#84$a!x]-cQ!#7H$!#58$S4bfcg01BmS4cQ19Q2:Q49O3fb!|Y$faO4Q1MQ3uQ!#4V&f1!wC$Q1RQ!#3V&dO3O2Q2}Q!wn$CRS4eQ1F!wl%3g01DZS4f!x8&gg01EbS4h!s6&in!#fU&20000S4ji2=1xi2>2bsn10112=00021112>01Q46Q4T!~/$Q3s!x^'7f1Q!~8,Q!~3+4SQ1>f1f4i2?1ci2@6c_regsi2A7c_f!s1%B4c_pci2C6c_fcsri2D!sM$svn0112?00015012@12A12B12C12D!t%+3!sKC:f1f2!sKC@f1f1!sKB44f1f0!sK>f0!}a,f2O3O2i2E<access_valuei2F2m'n200112E00012112?12Fi2G6resulti2H4acc!wB&G!sK'E12HS4kQ4hQ!#8h,lQ4f!s6/mi2I1r!sa%I00031!sj&0Q4OO3i2J1bpB012J!#3@$!z}+Q2UQ4R!#up$!#33-!~s'4VQ4WQ!~O>4bfcQ3q!zv-S4nQ!zY&4j!y`7kQ4lQ4m!t|<!tw-AQ4VO1S4oQ3LQ4Vg01FjQ37O1O2Q4o!t~;f0!t}04n!#6?%!|9%Q!|4$Q3w!|5$Q4gQ!{s3!u'Wi2K1o!u0$K!w%&36!vq-!|36!#6%,f0Q!#8LC!v9/2|!s{83r!#8x'pO2Q4ZQ19Q4[!s+$\g01HRQ36O1O1O4g01J5!s4%6Q!#8,$_!v1&4g01K]!s8%1L!#Qh%37!#a],4qQ3yQ37Q40Q3wfY!#@e&NO1Q3L!sU%O2S4rO2Q1Z!sA'g01MNQ!sb$O2Q4rO3eQ2|Q3tQ40!sO%!s1$g01O7!xR%!sG%1:g01P!#y6$LQ2GQ3yO1O2O1S4s!t/&:!u1$sO3eO<O6!{C+g01R@S4tQ19Q2VO2S4u!{S&g01RjS4v!{e+6Q!#7,%Vg01T_S4wQ4>!vW$?O3O3g01UJS4xQ2V!#<P%3O6!xJ'BQ4pO3eg01W;!yp$@!t/$X@!s3$!#QL7Q3BQ1?!$3N,!#aA03H!#PI34yQ3EQ1?Q4y!#Bi$zQ4@Q48!wB'@O1S4{!wE$@Q4zO2S4|!v<%4{g01YlS4}Q1FQ2:O2Q4|O3dQ2|Q2}g01ZnS4~O2S5!#^$'1[NS51Q4zO1Q4~!sR&1A!#?#$\NS52Q1DO2S53O1S54Q3LQ53Q3vQ!s?$!tg%O4O2S55!tR%54g01]:S56!s{%55O3dO>O6g01]kS57Q3ug01^LS58!#C,$1Q41!#;2&g01`5S59!#XT%gQ1iQ1LQ40Q1mfN!tj$!#a+$S5:Q30g01aeS5;Q1^!sS$LO2S5<!$#i&L!sP&=!s4$gQ1iO2S5>O2S5?g01b@S5@!u~+b[S5A!sk'Q2~O3S5BQ5<!#|V%5<Q5B!#|%&1c8S5C!sS+30Q5BdO4Q!su'Q5AQ5=Q5>!sp+DQ5?!sp'?Q5D!s2'C!sN+30Q5D!#>u$:g01cXS5EQ42Q!vD+O2!vb$d9S5F!#[n9!#@S4!#GP2!#F/$;O2Q3iO4!#A1%e!#Ar:4J!sX':O2!#G<+!sH%!#Uw%Q3<O2Q3S!st$!#GO14L!#Ay&WO2S5G!#GA'!#G0&!#\0A!sr&!#TM-eQ!#RH2!#R/%Q36!uL&Q3jQ!#Po&S5HfaQ!#PF3!}K=!s5;!s//2!s/-;Q3CO1S5IO1S5!$Jl,S5!#{41!s$5S5L!~G&5L!~G$5Mg01ehS5Ng01fT!#O30;Q14!s\%OO1S5P!#O8+!t8$!#O8&=Q3D!sA-J!#OS0!tt$Q!#Sr0y!t^,RQ3EQ5QQ5R!t^%SO4S5TQ48Q1uQ!vh$2}!#7K$gFS5UQ19Q3>Q36O3S5V!#Tv6!#oQ,28O1S5W!t7%XO1S5Y!tG,ZO2S5[!sh4;Q!#UX,5\O2S5]!#FK15^!#Ui3Q2|Q!#5v'5MO2S5_!#5v&Q!#5q$3qO2Q5_O3dQ!#5a&Q51Q5M!#5\-!#5D4!v&$!#5D$`!#5D&Q56!s^%5`O3dg01h3S5a!{d$C!#>=&!{s%!#Q:,!#Pb4!|9+4EO2!|66f0!|552i2L1y!|:$L!w`%Q5V!#:|%3qQ4wQ5QQ19Q5SO3O3!s?-9O3!ve-101Q5^g01i`S5bQ5VQ3pQ5ZQ5\Q48!x}$S!#6w%!wn%c!s4'\O2O9O4g01kQS5dQ5VQ2}!#9b$f0O2S5e!vy'!yA%=Q4EO3f0O3!t|$!sA-!#My'aQ1VO2S5fO2S5g!#U}%`O2S5h!s`&1s!#5S%D!#5SC!s+0iQ3h!#Nr%fQ3!#PR/BO2S5i!sU1K!#QB&S5j!#On5|O2S5kO2O2Q3Z!#5Q$!st'DO2S5l!tQ7KQ3c!sz&mQ3aQ3Q!#Q2-4J!#P\&O4S5n!#R-DR!sr&o!tn1wQ1xQ5k!#lv-O2Q3VO4Q4!#c2&4`!sZ&5h!#8#%!u8/CO2S5p!tD:!v%1c!wv&!$Ah$!v}$5G!#Tj2k!#Tj&!{3&fQ24feQ26fd!#mM8!ul<!s+%S!ur'Q3P!uO6N!uG'!u:25j!#VV-4^!sJ$!w&+5nQ!xr3!uj:b!uj&r!uj,!sH-faO2S5s!y/&!#:L,k!#]>&!u|&e!}i%f1Q5[Q!#5-2fdQ26fc!$'e-i2M2K0pB112Mf1!|M04!#ds%f_!#7^$tQ2~O3g01kmS5uQ1DQ!#G@$5gO2S5v!#uP%2}g01lIS5wf0!sG'sO2S5xO2S5y!sj$!#x-%0Q5fg01lfS5z!s1%n\S5{Q5f!#wb/p-0!t&$!s%%MQ2hg020FS5|g0212S5}Q1Dg021[S5~Q1DQ3|O2S60Q!s?$Q!s:&zO2S61!s:1x!#J%%S62!s9'yO2S63O3S64O3S65O3S66g022DS67O2!#y;&O3!$%$+230S68Q1DQ!s+%!$%4$3O2S69f3g023NS6:Q1DO1O4f1!sF&2O2S6;O4!#yz&g023lS6<!#z#6g024PS6=!sB:54S6>!sB7f5O6S6?!#z}A!$%~$4O2S6@g025XS6A!$%P&fO2S6B!#{@%O7S6CQ25Q2oO1Q!ty9!t:B!$&>$\O2S6DQ6AQ2t!t&&S6E!t$gbO2!s}$!uJ%!$Y;%2S6F!t5+G!t5a!$+h&6FO3Q6AQ6@!#~U'!s}'=!s}U!v'&!$,m0!~n$6HO3S6I!t3+!sl@Ig026?S6Jg026f!v5-oO2Q19O3S6K!x:-LO8!s$%!$$a@i2N4__x!$H=$Ni2O4__x!}z%Oi2P4__p!$,W$PS6M!}c1`f3Q1^f2!y_$O!$f-&!$NN&bf3!s0&]f3f4O2f5O!$Wr+Q1]f4!u{&NO2g027IS6OQ6NQ1nQ!$aG%8O1S6PO2S6QO!|`$R!#Lr$!s+8129!s+$N!s+$O!s+$PS6Sf0Q2d!$6O+fafcf1fJfWfYO8!$':-!t1%T!#Th$2}Q5wQ5f!#5;&h!sD%UQ2~O3Q!#5w$5xQ!#5l&!sS$qf0O2S6V!#5\/faQ5zfaQ5{fa!#5O:MQ2hQ5|!#4m0{O2S6W!s:&61Q63O3O3Q!#4V0S6X!$-p'!#4T%!#4:$f!s6+;f2!s;'O4O4S6Y!$/?'!|2:!{J:!#4494O6!#41G<O2S6Z!|d$!#3y&S6[O7S6\!}ki!{t&dO2S6]O3S6^!t;$Z!t;+_!t6C!#4T-=!sH<!t[@tQ6JQ!}>-!}9G!}1%!|s%!y+-`f2Q1^f1!#7N%`O2S6a!|_&1!$mm$!zR$b!}/&!s3$c!$ad+3O2S6dQ6Of3Q!|O%!|FFP!|=3cf1fVfWO6!|95e!|90rfaO2S6f!|0%!u:'!sG+f1!|+%g!sF%6Of2f1!$WL'6hQ6O!sI%!sX,!sG$S6i!#X^$6j!#XO%6j!uJ$f!uG+g027e!sc%!$VP8!vy$4i2Q1n!s1$QS6k!tp&6h!$UQ,QS6lf0Q1]fd!#4I%mfcf!|u$nQ6OQ6mfcO2Q57Q3u!#Y[%GO1Q!#~j2SO2S6o!#uc$6pQ1RQ3uO1S6qQ!#];$G!#];&S!#];%UQ5:Q30Q!#]'+!si$r!#]'&S!#]'$6sQ5>O2S6t!#[|/!sV&!vD&uQ6r!vG'rQ6u!#[|+!sN'30Q6u!#\i2!t&&!sk&vQ6t!sk'tQ6v!sk,!sN'30Q6v!$,&$6wO:Q5E!v20!#\g$28ES6x!vK1!#te$6pQ6qO3S6yO3Q!#]2'H!#N]PZQ3j!#J^%iQ5mO4S6z!#KX+FO2S6{!#Hf3W!#Lp$6|!#Hq2d!#N`$6}!#Hq$^!#LN0HO2S6~!#Ib9_!sz%70Q4HQ4`O4Q!#O3'5o!#Nt&O4S71!#N`DN!sr&2!#N`56}!#N`15j!tr/EO2S73!sx4!#Qy$S7!#K90d!#OI'!si/GO2S75!ti:!vN1g!|1%76O2S77!#LD%S78Q5GQ4J!#Ma/k!#M[&S79O4S7:O4O4fjQ24fiQ26fh!#O94S7;!vE=!s+%O!vK'Q4_!v$$S7<Q!uv+7!#OP'S7=O4Q!uL26|Q3U!tv25m!tv'O4S7>O4S7?!wu,71Q!ye3!v8:f!v8&@O2S7A!v8+B!wF0eO2O2S7C!#VV$!#PU+k!$-0'7D!tW%EO4S7FfiQ5[fhQ26fg!#m>I1!$?@I!$u1&7G!s,%!#mu47!%0M3S7J!#bg%7JO2O3S7KQ4:Q!$2s%!#b33!sg$!sM$L!sD&!$2~-7H!#bQ+4>Q6P!$2v%6P!sZ%MO5S7N!#b2%!wT&!w`@7BQ5G!vx+!vg'OO4S7P!$Yg+!#aj,!#b7+O2S7Q!w-2O7S7R!#aY/7KO2S7S!#aY15[O2Q7SO3dS7T!#a\/7K!#a\&S7U!#a_8!uW$O4O2S7V!#a_-!sa$7V!sa$Wg028fS7XQ1F!tk'fg!#tK'Q!#tF'7MO3O3S7YQ40Q4VQ4]!|e$>S7ZQ1WQ!#bH$!$0k:7Lf0!{O66z!w,,6|!#^Q&S7[O4Q6~Q!#53<72!}X,\Q73Q7=O4S7]!}J378!|00fO2S7^O2S7_!}_+79!x9%`O4O5fj!up&5[Q49O3S7afiQ26O5S7bfh!$n7$012=!#e,%7RO2S7cg02:ZS7dQ1FfgQ1SQ1YQ3yQ1WQ7Yf`!#zL41X!}a%eg02<NS7fQ7Y!s]$]Q1S!#yh+g02>@S7g!u@$Y!~l+Q4u!{-%2!s9,2U!s9'!#y&'7MO3Q!#yh$!sA$6S7hg02>^Q1SQ3y!#tt&\O2S7iO3O5S7jO:g02@IS7kQ7cO1O;g02B5S7l!#<]%HO1!xz$YQ1:g02CiS7mQ7bO1i2R1v!v9$Rg02DQS7n!#<m$7YQ6oQ40Q7h!$SW$:Q5d!sO%S7oO6!#=A-7;Q!|[$!|<4!#4D9!#4%7!#4\={!#3s-p!#4-4q!s95r!#4A&r!#3>$sg02F?S7tg02FkS7u!#p,,pO1S7v!#42,q!#ox;!tL$!#4M+1|!$@E&|!t5%wO4S7x!#4M/!{=0!#:41!#8{-|O2S7yO2S7z!#<z&75Q7>!|Y%7OO4!#4]5!#4`$XO1S7!vC,2S7|!#4e3!#4b0sO2S7}!#4b17QO2Q7}O3dS7~!#4b0s!#4b'80!#4b9x!#4b&81!#4b/sO1Q81!sa$2g02GWS83!um$!#oI3!#3h>LQ1:f0O2S84!#3r$85!#3r+S86!#8Q,]!vV$:O4S87O4fjQ7|!#?B42i2S1t!{6$Sg02IDS88Q7uQ1W!#68,wO3O3S89Q7yQ!~+%8!#n'+!#Ue%1WO2S8:g02IlS8!#\w&!~A/1VQ!s>-g02JJS8<!t8$>!t2$Q4v!sK16S8=O5Q5d!$B\&2L:S8>!tU$AO2S8?!v_$Z!v2$!t7%g02MgS8@Q1|Q76O2O2S8A!$58/DQ7@Q!#WK$!z3+!sV$f0!sU%BQ!sX+<!$/u$!sL/Q7@!sM%CO2!uq&!tZ%DQ5zQ7@Q5{Q7@!#fNA!#X$+!#f4'6WQ64!#Wu5!#Wr2!#Wh&3Q69O4f1!#Wo+!#WjC!#cQ`6IQ6J!#W`&HO2S8E!#a@3!#VBD!#Wt[8EQ6]O3S8F!#bd9!#`kI!#VX,O!#V^$S8G!#`S46`O2Q6O!#VW%VO2S8Hf3O2Q6c!#Vn%5!#YN$8If4O2Q!#_nU8Jf0Q2dfg!#VY,hf1f3fOfZ!#_n4!#VX$!zK28D!|r$8CO3e!sE3!z[&yO2S8K!sP78?!s5&88g02NES8L!|i&3S8Mg02O1S8N!||'!tN+8MQ8CQ1:e!#Q^-I!#Q^PbQ3Y!#Q^%pQ5oO4S8O!#A2+70!#J^2e!#8f$8!#>a%J!#Na0IO2S8QQ7]!#PZD!#R|$S8RQ!#PZ48P!#PZ2mO4!#6}/!#Kb%!#6p$!t/9!u-1h!yR&SO2S8T!#Lf&8UQ5G!#Rt13k!#Rt&S8VO4S8WO4O4fkQ24fjQ26fi!#Ox58X!tT6!#9%17z!u&-!#8t$YQ26Q!#8c:!#@:<;!#?}0!#MX-;!#@R25O!#?l,8Z!#@#38[!s95\!#@:%8\O2O3S8]g02P`S8^Q8L!#@5,hO1S8_!#?r+!sq$!#@5+!#@P-!tG$!sA,!$1e'5PO2O3O4S8`!#@2/!v8%!vk/!#Hl$!s2&!#@8&8A!#U~+!#<R%O4S8afj!#M^5!#?w+S8bO2S8c!#<t3!#?z/8]O2S8d!#?z2|O2Q8dO3dS8e!#?z/8]!#?z+f!#?z8!u\$!#?z$g!#?z-!sa$8g!sa$hQ!#?uF!}\27z!}B'!}5&S8i!}898R!#]$'8jQ6{Q!#@F&!{N+8c!{N5!#Ks$SQ88Q!#4J%7O3Q8Af0!#>U$!#4,,8XQ!wG$!v}4!$9[H!#HP:!#VC?3CO1S8k!xJ%l!xU,m!{</nO1!s$AS8o!{_'o!{_%pQ5Ng02QLS8q!zy&!{W0n!{<01\!sA-m!sA,!$9X/!u>$!tr,O1S8r!$9]%8!#J9$8sO4S8t!{v&!vj$!$9]%2R>S8ug02R\S8vQ19Q8A!{O'\O2S8wO3O1S8x!#He8!s+;!%R:+O1S8y!v55zO2S8{!s{7!s%-!%Rp$S8|O1S8}O1S8~!sh+90O2S91!$:J192!}7BpO2S93!}728cO2Q93O3dS94!}71p!}7+95!}7:t!}7'96!}70pO1Q96!sa$7Q!$:N7!|_5!|N%!#8-'!#9h-!#>S%SO2O2S98!#f3+!|w-f0!|v;!$:\&8uQ!xU'g02SIS99O3O1!#VX%8c!$:q+8sO3O3S9:!sB-9O3S9;!$:w192Q5bQ8xQ8bQ8zQ90!$:r%8s!#Tu%!x[$9!#H>$DQ!x#%=O9O4Q5dQ8x!w1$!$:f&!tn+98Q!z:%!$:k0!sF+!v3/1]fj!#<{$9>!#A@$!s`,!$:k'M!#@TO4JQ3U!#@T$75Q72O4S9?!#?|+KO2S9@!s^1KQ3a!#>B$9A!#>j2i!#@r$9B!#?b$o!#@r0MO2S9C!tZ7KQ3P!sz&DQ73Q6|O4S9EQ8Q!#6z+!#\[%O4S9F!#A[Df!su&G!#A[59B!#A[170!tu/JO2S9H!sx4!#Cs$S9I!sx/fi!#BD'!si/LO2S9J!ti:!vQ1l!x@&!w1$L!#B=&9MQ5GQ7!#C,0k!#nG&S9NO4S9O!{t$oQ24fnQ26fm!#B=59P!#FIE^!vN'Q6{!v'%!uv+9IQ7z!uV'!uI29AQ5l!ts272!ts'!wq%Q!wo3!xD2!~Y51]f!$?Y$S9R!~c%S!#oz%O4Q!zK3!vs79RO2S9T!$?+,5o!#mA/k!#m;&O4S9U!s,%VfnQ!$<4&8{Q!#6p4WfmQ26fl!$<70T2K!%P:$T!$<7'!}q;i!uK&X!}q-S9Y!#|#$7iQ!%2:%\!#Lc%8wO2S9ZO3S9[dS9\Q9[!#UR%9!sO%!t;&g02SnS9!#Wj'!tC-!yj%^!vc%_f0O2O1!$-D-1Q1\!#aG$!u/'!sm+!w:$1\!sX+!$/B%9_!tI/Q9]f0!sL/!s~%S9`f0Q9^Q5zQ9^g02TKS9a!t_%Q5{Q1|!%6e1!%6b1!#Ud%!#Ub+!$6[\!$+j$|O2S9b!$6MG9b!$'p1!#T8:!$4a,|!#Sm%|!$&n%f0!#RV0S9cQ5@!sT&9K!sT%9K!sT$Q5{Q9K!v-18GQ!#S^&m!#S^,nf1f9fUf`!#S^2S9dO3O4!#R=&!x8+9^!x01@!sD0!zV+m!zV&e!x`&S9f!sY'!sV%!sS/n!sS&g!sS+hQ4!xh$100!#?7&9f!s:$S9i!t@-h!y:+!$'c%V8S9jQ9fO1f0O4Q9iQ!$,419]!$+i%4~O3g02VYS9k!|5%!%\l%!&#d&9lQ!s@+!%^`$1!sj,2f1!sj&S9m!tv&9m!sW,3f2!sq,g02W2!$,KCL!s+$=S9n!u&&9l!~c$L!s+$=S9of0!vR,o!vR&pO2S9q!%C@%!tN+Q!s9$O3O1g02WSS9r!#=b+R!#=bO7!#T9$K!#7O$9GO4S9s!#:2+PO2S9t!#6724!$$t%9u!#:72n!|G&vO2S9wO2Q8R!#;'0RO2S9x!#7685i!s}&yQ9HQ9AO4S9!$'L,NO2S9!$'L4!#?p$S9|!#9~&O4S9}O4S9~!#>-A5p!sa%:0!#>-6v!#>-19D!u>/OO2S:1!v74H!sx&!$'9/fnO2S:3O2!#Ab$:!v/0QO2S:!$&EHq!y&%:6O2S:!$&E':8Q5GQ9IO4Q!#A^+k!#AG':9O4S:!$&E$tQ24fsQ26fr!#>45:;!yEE5o!vT'Q9@!v1$S:<Q!v#+:2Q7z!u\$O4Q!uL29uQ8Q!tv$S:=!ty,9G!ty'O4S:>O4S:?!#>=3zQ!xg+9|!#>=8p!v;&@!#B},O4Q!z{3!vy7!sZ%!vl&AQ5G!zt$!#@G,k!#@A&S:BO4S:C!vl$sQ8{frQ26fq!#=v-f0!#<a%1[Q:@!$EY%8_O2S:DO!%Kk$ZQ1D!#;K$!#;D&:Eg02X2S:F!sZ$VO2!~J,1V!sP$S:GO1S:H!s<&:6Q1]!zj$VQ1x!s5$!zh$!tE$!s3'!#68,XSS:I!s@'Q6OQ1\!vP&J!#:5,[Q1]fr!s?&!%pq$S:L!sW%:!%rF&!sz+Y:S:MQ!sN&!sz$!ty$2S:NQ1`!s7'!sz$s!sr&O!s-&PO2Q1^Q:P!#9e$!sz-aS:QQ!sN&Q:G!u{'xQ1]ft!sd&!%d>$!v_&!s_&ZGS:SQ!sA'!s_,!tM$u!s_&!%gI%:T!#9t+xQ!s<'!sT+!~Y%S:U!s>+:Ffw!sa&!wG&fx!wF/fx!v:&Q1[!s2+!t2+:I!s:&Q!w31fy!t7&!v]&:V!s`&!s^'M!sH&Q!vo1fz!s^&W!vd&W!vd0Q:Q!sH&!v^/f{!vS3Q:S!s;'!vM-f|!s9$f|!vA-!s:&!sG&}!s3,!s%2!$Yj%ZmS:XQ!$Ye&[YS:Y!s1%\BQ1D!#u?+S:Z!$Ki&}O2S:[O3!#rt+!$Kt'!sc$Q:ZQ62O3S:\!%um$Q!t0'!sh'~O2S:]!s:&!sZ,W!sz,1!sh$!sc$5|Q64Q67!#33%!#s|@!$Y~$4O2!$Lm-S:^!$M/'!sG%5O2S:_f3!$M9-!#tJC!$Ze:\c!#F>UHQ2wQ6D!#E^&6S:`!#s-'!s`AFQ!%]J&g02]GS:a!sw&6ZO3!#uS&2!w}+b!%XF$zO7O8!#u\C<!#HXXJQ6HO!$Y%H!$MaIH!$Ma,!u+Z!voK!#wb$6FQ6HO3S:c!v}+Q!vx,@O3Q2t!vhN!t@@:b!xk0!tuJt!yH1!#y@Si2U4__x4!s4$Ui2V4__x5!s4$VS:dQ!#3#1:Gg02]jS:e!#HS%:f!#Gw&!#6L'f5!$QD$!#4T+JQ1`Q6cQ6Of2!#5w1!se&Q!#z6$VO2!sm,6O2f3!sm-!t6%4!#<:%gQ:g!s?%!s+8!#zX6U!s+$VS:hf0f2f!%+S$f1f8f7f=f>fwO9!#Mz$i2W2r!#O6$Wi2X2q!s2%Xi2Y2H!#NF$Yi2Z2H!vu%Zi2[2H!w/%[i2\2H5!s2$\i2]2H4!s2$]!s+$Ii2^1q!s1$^i2_2H3!s2$_i2`2H2!s2$`i2a2H!x&%ai2b2H!tK%b!s+$;Q8@g02^GS:iQ:!%i8$!~1&jQ:@O2g02^dS:kQ:@Q8_!#SyP!#SbK8_O2!ze+!#S0:^Q1\!sP$!#Rx0S:lO3O6O1O!uf%T!s=%!s2-T!s>1012T!#O>&YQ4~O3!%;<%8>Q1W!#~e$:mQ1!$/v+8wO!%:],1:Q8wO!%7d&!#EK'8:Q8KO!#Z3&!$#@&:m!s5&!#qo$!t-%3S:nQ8N!t<'O6S:o!sV'nQ8w!$#9$S:p!#r5+MQ9PQ9VfnQ91!#\11!#zEZ!#n?,4<O1S:!$;;%S:r!#n@3:s!s95t!#qb%:tO2O3S:uQ!#z>-!#q]-!sd$!$;E8!t:$!se$v!#zT27v!s?%wO4S:!$;H0!#aFI8wO2S:y!#a+,!#`6%:z!%e}+!#rw,!#p?,:{O2S:|!#`<3!#p-/:uO2S:!$;;291O2Q:}O3dS:!$;;0:u!#p-';!$;;9:!$;;';!$;;/!sa$;1!sa$2!#z?G9?!#cm+9AQ7z!#jg&9CQ9FO4S;3!#Rl89G!#S>&S;!#fA084!#fA,!#g^':|!#g^4!#zM&!{5$!#zB3!{3$!wJ$!w$4!#zBw5JO1S;5!xK+;6!{--;7!{?1!s$5S;8!{Q&;8!zQ$;9Q5NQ!#z07!st$!#z08!tD$!#z0;!tm,O1S;:!#z0%;:!t?%;O4S;<!{j&!vX$!#tO2w!#g2&;=!{@42!vJ-;Q!#yW5;>O2S;?!s_7;Q8}O1S;@!sS,AO2S;B!#iP1;C!|:A;9O2S;D!|:2:|O2Q;D!{=$E!|:0;9!|:,F!|:9!v/$!|:%G!|:/!sa$;G!sa$H!#yB8!{b5!{Q2:y!{Q4S;Ifof0!{S;!#y&4wQ!#x}/:|!#x}+;;!%4p,:|!%4p5S;JQ;CQ5bQ;=Q:{Q;>Q;A!#xz%;;!#xl%;>O2!s1'AO2O9S;K!#xw$!vi+4~Q;=O3S;LdS;MQ;LQ5u!s>&2}!#aZ+O!#aZO5j!#a$&!#Z`';N!#Z`/!#]?1k!#a<$;OO2O2!#Zz%Q!#^l19|!#y3';P!#4j/!$:x%O4S;Q!#wZ::!$cZ6;!#V3%!#T+%2!#Ze19D!#_{/kO2O2S;RQ74!xh%!$_xE9gO2!#s%,!#uL03k!$1a&O4S;SO4O4fqQ24fpQ26fo!#_X5;T!#|[E`!#b4&Q6~!uH$S;U!uK07z!u94!{E2!te-VO4S;W!{u4!wH1:y!#94,!v3EeO2S;X!v6-6|!yA%!v6+!#|u+;Y!s,%Zfp!|P%f0Q;?Q!#3g4[foQ26fn!#_A-!#Bt%!$LC&`VS;\Q9L!$MZ$;]Q1!$LC1Q:iQ9e!#Xz$;^O2S;_O!$LA09KQ1!$LA0:if0!yX&S;`Q!sX+!$LA0:i!sa$!sM&a!$LA'9LO2S;bQ5zQ9KQ9d!$EU3:iQ;!%7$$O2Q;a!$EU2!sE%8:!sE4;]!s5&88g02bCS;c!up&3S;dg02boS;e!v''!tC+;dQ;a!$EJ2OQ;TQ!wH$;B!w+2!#E4Q!#9g4!s/'7GO1S;f!#9l-g!#:#4!&gR3S;i!#<k&i!#;R$jQ8^Q;c!#<k6h!$@381GQ!t:$!#EY8!tb$!t$$kO4S;l!#E@/!|$D!{^%;_!$-#+9CQ!{:%fp!#E:5!#<7+O2S;m!{:4!#;{0jO2S;n!#;{1;BO2Q;nO3dS;o!#;{0j!#;{+p!#;{9l!#;{'q!#;{/jO1Q;q!sa$r!#E7G!#8@17z!#7~,!#7N?!#4d's!#4d/84!#4d,!#6+';m!#6+4!$@[,;cQ;X!{[$Q;_!#E?%g02d^S;t!~#$!|V&O1S;uQ;ufmQ;^!#;y%1:!#U_%;uO2S;v!&6ultQ2wg02e;S;wQ!$UH%H!#Zv'!#YC@S;!%1p&1Df0Q:iQ1]!#4/%S;!#f{$O!&7A%S;zf0fo!&7D0O8!#3F-fmO2S;{Q;_!$&\%:Q:!xJ%!#>8&Q!#>8C!#r-1!#=q1m!#=q%!s'$}!#u%%!#rK$:>O4S;!#vs99y!#=G6|!#=G19A!#:d-!#rI';{!#r/%S<0!#r2$!#q9'24!#q94!#<M&<1!#@jEm!#ym&!#yj&!tN07z!#sO3!{-2!#rx%O4O4S<2!us3!#u@184!#AD9!s+&!#<G1p!#?T02O!$4:-k!#A_,<3!v,$rQ;mfqQ26fp!#;}5!%,B-P!%,B5]fn!&B\$<4O2!%,I$<5Q!%,A'PfnQ1jQ<4!%,@%]!%,@%!|UN!$0cV2tQ6A!&@c-!sS@y!%@m6jO2!#e<+!}FC<6!sZ$`Q1^f0Q32!#pp$33!}N&j!zh%!}H&<7f0fp!}H2!%-@0PO1O2O6Q!%-;-P!%-;'!w#$!#nP$!#=4&QQ<!y2'!yfD!#FN-oO2S<8O2S<9!y{-!y0=!#T&<!#=l1;!s/1!s>'!&>?&S<:!#=\3<;!s95<!#=o%<<O2O3S<=!$}{2!#=r-!sg$!sM$>!sD7:!#=u+4>Q2ZQ!$pT$!&M6%<?O5S<@!#=p/!viPlO2S<A!#L%/!vf+!#=z2!v,'8|O1S<BO1S<C!um+2S<D!}G4S<E!#>5/<=O2S<F!#>52mO2Q<FO3dS<G!#>5/<=!#>5'<H!#>58<!%o>'<I!#>5-!sa$<I!sa$JQ!$~:0p!#QV%<8!$o$+<?O3S<KO3S<LQ40Q7ZQ<AQ!$~1@<>!$~1'!$'PNfpO2O2S<M!#6o,!#84$O5fs!tj&;m!$M>$<Nfr!$}4$<Ofq!$}43<EO2S<PQ!$}/$p!$5f$!#51$!&hl,<AO1S<!&c8,Q3yQ<AQ<Lf!wg$!$}Q0<!&#b$7fQ<LQ<QQ1]Q<Q!$}I+!$r>%<L!#6L'!#J0%<8O2!zW%!$r1&<QO2S<SQ4x!w2$>!w+$Q4v!tr&O6S<Tg02e^S<U!s:$!{G$!$}N&!u=%VO5O5O:Q7kQ<PO1O;Q!$}A'Q!$}A$<!vy$7mQ<OO!%ML$RQ!$}2$Q!u8$SQ40Q<Tf0O6Q7oO6!#Ml'gIS<WQ<A!#j9$<XQ!#Ml,;}!#MV&S<Y!&'#1fl!#j0%S<ZQ!sD71|!sD%[Q<!%|w$:Q<[O2Q<Zg02i6S<\Q1|fl!#L+$!vc2AO2!t++]Q4v!t;'!#LV&<]Q<[!#MD+<X!s5&!$w;$!uC%3S<^g02jmS<_!uV'!sg,^Q<[!#M?2RQ:;!{1B!#?w-S<`O4fsQ<D!#?z1!#MlB!#cg:!sM'!#kr'<a!#6V4b!s95c!#6i&c!#5f$dQ8^Q!%$A'!$fg-!sd$!#M?+!#6c/a!sA&:wO4S<e!#M?0~Q26Q!uf&!#Le4!#5Y0f!#C%3!#5V0dO2S<g!#5V1<DO2Q<gO3dS<h!#5V0d!#5V+i!#5V9e!#5V'j!#5V/dO1Q<j!sa$k!#jvHs!#D$+9uQ84!$?x&9xQ9}!#Le;0!$:}'<lQ:1Q:!#GJ&:O4S<mO4ftQ<f!$<:4!#LZ,7uQ;{!zv$Q;}!#js&!|c%;\Q9!$~x$Q1!#XA28;Q1U!w>%n!#X;/:!#sq$!{V&;\f0!sh%!sM-!}K&n!#uE1:iQ9Z!#W;&<n!#W;,\!sz$!sl'eQ99g02l\S<oO6!#Nn%!tw%3S<pQ;e!u,'O6S<q!}0'pQ<n!#uZ%<r!}3,S!#c&O6|Q73!#I>%CQ9|O4S<s!$?%+!#KE2]fo!#L7$<tO2S<uO2Q9I!xF$!sM$!tN$O2S<v!sf&!x4%!xK&2!#c@&O4S<!|'$xQ!$DXA!&B[%<!#Lt6<t!#Lt+S<zO2S<{O2Q9G!#K<-9uQ<9!#SO$<|!z=%!t88!t,/:KO2S<}!$@%&<~Q5G!#LQ13k!#r\'=!s'$1O4O4fuQ24ftQ26fs!#Mn5=2!tc'!~d%!{5:!#\:H!#5L:!s%'!#\2/=3!#5C3=4!s955!#5V%=5O2O3S=6!#\2/1m!#5;+!sd$!#qw8!t:$2O3Q;kO4S=7!#z10~!~W<!wH%<nO2S=8!$Il$!~_2!vM$!#Dv5;Q<BO1S=!'=,+2S=:!#3'3!#6;/=6O2S=;!#6;2fO2Q=;O3dS=<!#6;/=6!#6;'==!#6;8!ua$O4O2S=>!#6;-!sa$=>!sa$?!#6;;!{r;<yQ84!{;+!{&'!z-+=:!z-5!#5c&<pQ<n!#5X08>Q9w!w'&@Q!#5[4@!|d$G!yo?!w>/!s%t!&taT!s$ES=AO2S=BO2S=C!#i>2!%ul&!~[+8@f0Q=AO2O2S=DQ!sX+!%6Y39v!sM+E!#i>+wO2S=FQ5zQ9vQ5{Q9v!%6Y=!%6\3:[Q66O3S=G!%6TG9f4Q!%tg-:^!$A0E!%g@O6O6Q6[O7!%70`DQ6AQ!%rA'!$>AC!$?S\!%6g,!u&b!$?/+@!%sN%Z!$AKI!$75F!#Y_&9bO3S=H!#ZBG=H!%hf5S=I!%99UU!s+$PS=J!zN4`f4Q1^f3!%i$$=K!%98%`!%9>$f2f4!#NP$^Q1]f4f5O2f6O!%rr3|O2S=!$Qu%=L!%i1>!$>5BPS=M!%iF2qfsfpf1fZfhfi!$>;&!#\3%!%9o7=F!}a&Q=E!%9o5=F!#ME&nO2S=N!sP4=@!s5&!$9U$!#6@$3S=OQ8N!#6N&!tD+=OQ=E!#M$2T!$aSP0Q6{!#Bs%{Q:2O4S=P!#@I+!$^v2]fp!w9&!w-$Q9A!#Bp0TO2S=R!#9L2!$bU&=S!#Ad/!#n5%O4S=TO4S=U!#C%A!#Dl%S=V!#C%5=Q!#B|$=W!#xB&=XO2Q9|!$]=-9yQ<M!$%U$=YO4Q!#Dk'!t82!#C%/!$%Y$!#fa&!#>l&!sR&k!#E?,=Z!s,%[fvQ24fuQ26ft!#\C,=\!#B~+!&bI&!#<z==8!#<zM!#CPQ!#;T1!s8%!$6C'S=^!#:x4_!s95`!#CK&`!#CK$a!$>o/!#CK/_!#CK/!#R>-!t:$!#Cf,!s\+m!#g:$S=b!#a]0!vP=!w}%=C!#Hi,!vX4!#Rh4!#CS+S=cO2S=d!#@v3!#CV0aO2S=e!#CV1=:O2Q=eO3dS=f!#CV0a!#CV+g!#CV9b!#CV'h!#CV/aO1Q=h!sa$i!#CV;!|G;=VQ84!{h+!{W'!zd%fvQ=d!za4!%9L1<uQ<nO3Q=C!#Ca-DQ:iQ<tQ1[!#M-&O2S=jQ!#@l'=!'Z3%f0O2S=k!#@d'!#xO';uQ;uQ<zQ=jQ;vQ:F!#Mw'!$d&'=Q!$_b+=WO2Q1[!~A'O!$_\-!s;'Q!$cj4q!#4X%!%&$%=m!#8s%!$u/$!$_h,Q!sI&Q!$cZ4r!sj&!$u6%=o!#:/$=o!$_t2Q!sI&!$cU2s!sg&!$i2$!$`$0Q!s<'!$cP1t!sZ&!$l{$Q=qO!$cP,!s<&S=r!sW,u!sW&!$eX$Q1D!#rP4!#D17\Q6!%S\D;f1Q69O!$]~Y!$YEQ:b!#@7%t!$YE52tO3Q6F!$YE6!$Y-@!sg$2tQ6HO3Q2wQ!#~B$=t!ss3!#@hJS=u!vs,!$WG-2!wO&v!$WJ+1!$WJ6Q1w!%SB%Q:iQ=v!sH/!#@24S=wf0f2fxf3f8O4!#?k,!$V2%!s+$^!s+$_!s+$`!s+$a!s+$!$Um%O8Q=Bg02nES=xQ<t!y91=JQ!#A34rftfqf1f[fifj!#A33!#em'{Q=C!$$Z'=!#h[$!$$Z&V!#?sO8RQ6~!#?s%tQ9yO4Q!#?3'!#>31=n!#?f$G!#?f0!|$$y!t/7K!#@v&S=z!#@y&!#@v/!$#B%!sv$!#?nA5!so&{!#?n6!~f&1!$%g'u!#?O-!#\M0f!&Hp$9D!u<1UO2S=|!tK9!#@%/T!#@%0!#@z/3k!$CQ&!s$%fxQ24fwQ26fv!#[x4!#DXE2!uo'Q:1!uL@Q=l!uM/!u@2=V!#a5'=}!#By/!t}-S=!#Z\9=zQ84!x'5!vr/qO2O2S>0!%#E$>1!y\/!s+0!vk2R!vk1!#`j/3k!#F+,>2!vn$wQ=dfvQ26fu!$'Q6!#H^&U!{i8!uV>!yj6l!yj2!uv'!uS'!t`%S>3fwQ24!tc5!#EM&>4Q=[!#>96!#Dm3;!#DX02!s%K8kO1S>5!#DZ2!#Dd,>6!s957!#Dw%>7O2O3S>8g030>!#a$5>!$Sy,11Q5IO1S>9!s@$5O1S>:Q3EQ>9Q>!$Sm$>;O2S><Q48Q=\!#CK/>8O2S>=!#CK2dO2Q>=O3dS>>!#CK/>8!#CK'>?!#CK8>!$Qt'>@!#CK-!sa$>@!sa$A!$Qt2>3fwf0!wx5!$Q9&!#|C$=dQ4wQ>9Q19Q>;O3O3S>BQ24g030jQ=cQ23!ul$!$PU&23O2O5S>CO4Q5dg032VS>D!zO+>4!v,&1tQ=\O2O5OD!#QZ,Q!#Qy%f0!&<v%;ODi2c3sfE!s5$cOD!s-3i2d3sfA!s5$d!|_'iQ9!&1m$!sq1!sZ%!#8r+N!#8rC!$L|1!|/0]fj!#<c$>E!|%$!$?X,V!#7p:!%,71!|s%>E!|s2!$730!%K[0fj!sI$!$DO524!$LD4!}5+FQ1uQ;IfoQ;B!$Vu44eQ;=!vH/!vJ'!se$Tn0112J01!$VM$f0!$4B%!$i}$J!sT,!s0+d!s+$M!st%!s2-M!sv$M!{C't!$jQ$!&K+%!&Yr+Q5y!%<r%!&YX'Q!&Kw,6U!s^0!&Kd,6V!s^0faQ!&CC,6!%=[$!#Av&!%='&6g!s=&^f1!&BJ+S>GQ1^f0!&OM$!sO%i!%<b$>H!#B/%>H!#[t$3!s['g034B!%<ZK>I!tY&>GpB!%<Z,>JQ6nQ1^fcQ6mO2!#iK%4PQ99Q!':9$!%}v%!$pn$!$4M%!s4&!#4'$KO2S>LO!#xP5!sM+S>M!#gM&S>N!#xS54Pf0Q!sk$!sP,!$'>1Q1\!sH$O2Q>!&yw$:Q>MO!%yU,9Z!sG&S>OQ4v!sW+!#CI&>O!t+$!#\r&4PQ8w!tC,eQ99Q!#x}&7u!uw$!$3D&>K!#4;$PQ8<!s?$>!s9%!t$+PQ>M!#]82!&+<$FfiQ5]!&+<]T!#96+Q!#9I4R!#9I&!&s0$>SQ7t!$&?8!sd$!#sg6j!s<$>KO4S>T!&'7P>MO2S>U!&'+6E!&'+:!s%'!&t1%>VO1S>W!uJ+2S>X!&'9@>SO2S>Y!#:r15]O2Q>Y!&sP2>S!&sP@>!&sP'>Z!#:l/SO1Q>ZO3d!#W6;!&&I$7`O4fjQ>X!&&85!{-$S!y4%!#s</g034bQ>MQ4tQ11!+>m$>[Q3BQ>[!y+&5OO1S>\O1S>]Q3EQ>[Q>]!xR%^O2S>_O2S>`Q!}&5dO2S>aO!$&$0>aO!$&$/g036P!#ez%!|S$>_!|h%!$ZG,>`!s5&88g0370S>bQ>Mg037\!tu$9Q>^!{}%cg038GQ>MQ>^!|~/cQ>!$ZQ3IQ!%taF>U!%ta1!w1?!|\O!s>=>\!|f/d!|y5!#vG3S>f!}4'f!w`%gg03:7Q>b!}67e!#aR;!t<$!};$^O4S>h!};<!&2&6!xJ$S>i!vO=!};3;Q!|~1j!%j+@>gO2S>k!|~2>XO2Q>k!|~4g!|~Bh!|~+l!|~0gO1Q>l!|~?!s+/!%t4184!%t41!#AG2!%jP$7[O4S>m!%}Q28U!#A&/!ue$nO2!%}5'8V!#K=$oO4fkQ>j!%tT<!{X$!#~^0<WQ7^!wj&pQ!}e5]fg!}j$O2S>q!#;k+r!$?\2!&dc&!sp%s!sW%tQ!sO7!su'uQ>r!~^'uO2Q>tQ<\Q1dff!$@$67^O2Q!t#'vQ4vff!s5%!~,+vQ>u!~}-p!s5&!#;u$!u[%3S>wQ<_!ui'!sb,wQ>u!~i3J!#Y+O3Q!%jX&!%KJ'>x!%dh/!#GW1f!#GW%yO2!x;&O4Q9HQ>m!#GW;I!#GW6y!#GW1!%d=070Q!&Gq%!$m@/!s+/!$XZ1XO2S>z!$4z&>{Q5G!&Vr$!&Ve+k!&Sm'>|!#V$$flQ24fkQ26fj!#HA6}!tG6!|32>i!|36!{;;!#pwB;!#6L3!s%$!%0Q5>~!s94?0!#66%?0O2O3S?1!$C];!sd$2O3Q:v!$CE$?2!#5t;!&2_7>q!&2M+!un2S?3fk!#@16;Q>VO1S?!$77'S?5O2S?6!~X4!#6#/?1O2S?7!#6#2jO2Q?7!#6#2?1!#6#@!u^$O4O2S?8!#6#-!s^$?8!#6#J!|1284!{oK!$_y%!vp1U!{O:>!#aY/fh!|6%!{:&!{%%S?9!{+$?6!{+5!$DZ0>nQ>aO3Q>q!%0O3JQ>}Q!w|$!wR4!zo:2!s57!s;+!#>O65IO1S?!$[P,S?!$[J3!s$3S?!$[Z&?!$[Z$?=Q5Ng03:!$=A&!$r2-?;!#>H;?!$[V,5QQ>!%/v&!#[/%?>O4S??!{h&!v#$!%'C'!',X$8TQ>qO3O1S?@Q!'<x7!{</AO2S?!$zO2?C!{MB=O2S?!%/82?6O2Q?D!{M4=!{MB?!{M+E!{M0=O1Q?E!su$a!{JQ!#8U1h!#;V&?F!#8U7!zV%f0!zU;!%/F&?@!#]<%?6!%/6+?>!%/6,?6!'=$6?CQ5bQ?@Q?5Q5ZQ?!%/3&?>Q!'<p'?A!'<p$Q5dQ?@Q!&$y1!xH%>zQ?F!&$y7!sF%9!+\R,j!uj+G!&$q4NQ!#Z?$!~U6?!#[O:Q!%/2$dO2S?HO2S?I!#[]/!&#90;V!%{13MQ!%,u%Q6~Q9N!#:r%oQ!'68,!zF3!#\#5i2e2K!+JA$e!%y#-!'?b-9>!#Ui,fi!v#&!{x%J!%w3-!$>]%TO2S?K!#Zt+8uQ!'6F,?IO2S?LO2O1S?M!'6H09RQ5z!s+${Q9R!#so06MQ!'%[4kfmf1fTfafc!'%[5?NO!%t/,5wQ9R!tS'G!u9$1S?O!u7/?L!u+2Q9e!%zD$S?P!ty1?HQ5z!s+${Q?H!$A69!'%+-!'$]D!'#FC!&~Xf!$@SF^O!$=BF6^!'#&k6aQ6bQ!&~S,Q1]f3!|'&Q!$&\$?Q!&~\]mf1f`fa!&~\5?R!y:3KQ?H!xa%S!%zF4!y%$Q!$c9$!~n&TO1S?U!%z>-5wQ9gQ!${W$!sK&!#c_&!#}`&2}Q?T!#bn$?W!t,,?VO1S?X!%z6,Q9jQ?T!%z1%?WQ>IQ>Jf0Q9pQ!%ui$!vB$Yf1O3S?ZQ1^Q?YQ9p!&~=1RO1!&zj$!$wV%R!&}q2`!$wW%!&{k3RO1!$tQ3!st$!&{X/SQ!$UN'!#4S/!$^_0!#5T1p!#3P&2!$^v1S?[!#5Q+<w!%rK2:8!$<:&Q9CQ:9!#5Q%tQ5[!$Vd27KQ!&qG1!t%5::O4S?\O4S?]ftQ7Q!$S[3S?^Q7TQ7UQ7W!$p#1rQ!&nz$!&nn]!$\y@q!vC,!$\s%<vQ<w!#8k-=T!$[82<~Q!#zd%Q9{Q=0!v@%O5fuQ7aft!$p+$?_fs!$p+3?^O2S?`!$p+%r!&n52kQ7eQ7j!$ms$?`!$ms0S!&l6,Q7mQ?_!$ms1S!&l#3!&ks0!y\$!wK9Q7sQ!&i2=!z#27z!$e`5?\!y;$7|!$Y'47~Q80Q8!%RlH!wv284!$C]$?a!wb==1O4S?bO4fuQ7|!$Ws<!&fL$!&e6/Q!&e1$:7O2S?cQ1!$Wt51|Q:!$oe$?d!#lX/!%wo$!$;c&8BQ!sF+!&dr6:!&ep$?e!$U?'!tC%fQ5zQ:6Q5{Q:6!#=&Eqfsf1fZfgfi!&^oI?!'B6$?e!$K~58K!sE7?c!s5&!&Q;':7O3S?gQ!&^Z$:7!t9-?gQ?e!$Ks4=]!xKE7z!}+2S?h!yb$!x::Q8]Q!&We1!sW%!t2/!$KS1!~O%?d!#5]/!$Dd$S?ifuQ8c!$DE48eQ8fQ!&UwI!$Mn17z!$MT&=RQ=TO4S?j!tr4}Q:5Q!{:'!$C@'8c!$C@B7yQ<}O3Q?d!#Py3!w9$!uH9Q8pQ!&RE'!sI$!%R`1?d!%W;&?k!&@]7?l!vC594Q95Q!&O':!uk;!xk+!#70-!|1&O!|1%m!#74/!v<'f0!v;;L!uE6!%U#%9:Q!&NW3?lQ5bQ?k!&NW59<Q!&NA+?k!#LF2!t+&m!&NAL!$7p%!&N76X!#b'O9AQ9!%PZ%9xQ<yO4S?nQ!$;Y'!$:Q1=!'^T$:!%=w$!s@$!tA$O2S?o!t27K!$=7&S?p!$=:&S?q!$==/!$UD%O4S?rO!$<:B8Q!su&s!#c$2=r!$5F,0!$9>-!$5z0ft!#=,$|!u:1WO2S?!&28E1]!&'}%S?uO2S?v!$8R-!$;'/3k!$y$&O4S?w!z+$zQ24fyQ26fx!z,-!#cC&?x!wwFI!uz'Q:5!u_57z!uP'!uC2={!$<u7!tp+O4S?y!wC3!wp2!|i6U!|i%z!$B:+!$B,:!sc/!s]%!vV+!$=503k!$B:+S?{!s,%|fyQ9WfxQ26fw!#Ri-pB!&LdD!$=A%!#49&}!#Il$!&L:<Q!&L57!x^%~!ug$@0!&L5O!v>$!&L54@0Q9`f0Q?~Q5zQ?~Q!&Ke$?uQ!&Hy-?u!#Ma%u!&Hy'?u!#=hEwfyf1f`fmfo!&Hy3@1!&Hy7?~!&HyG!&4$$S@2!uL&S@3O!&Hy;!&4?%@4!sS+5!#Ml4@3!#Ml$@!t^-@5O1!#Mi1@!#5D$4Q@6Q9nQ!&F^0!&4p%@7O2S@8!&F^3!s9$!#7c$!&FY,]!#6+PuQ:1!zu%?tQ?sO4S@9!#3J+[O2S@!{_49J!#4a$@;!#3O2y!#qO$@<O2S@=O2Q=!'Fo1]O2S@>!|^99C!s}&?Q=|Q={O4S@@!sa,YO2S@A!s[4!&D|%@B!#3D&O4S@CO4S@D!#6xA9!$L}%@E!#6x21xQ@<!#rz1?p!u>/ZO2S@F!sx4@!sx&!%BI0yO2S@HO2!#:+$@I!so/!yV$!&]gH!%PW$S@K!#3q/=zO4Q!#:J+k!#:3&O4S@LO4O4p+01@Q24f~Q26f}!#7L5@M!y?E:2!vN'Q=y!v'$S@NQ!uy+@GQ7z!uV$O4Q!uF2@;Q=R!tv$S@O!ty,?s!ty/PO4S@!%{J3@@Q!xa+@B!#7U51]!&=4%S@R!#;q,O4Q@:!vsE@!$L`0=V!#9\/k!#9V&O4S@!%Z[$~Q8{f}Q26f|!#7Y-!&FM-@RQ:DO2Q:EQ:FQ@!&BI&!$`e&@K!&Ei/@!%e7&!sa$!s3'O!$`m,!s;&!$`m5!&?I$S@!&Bx$S@U!#6T$@!&Bp$!$`m-!sI&!$`m5~!sb&!&B3$S@!&Ac%@!&Ac3Q!sI&!$`m1!ys%!sb%!+zx$!$`p1!s<'!$`p0p+01A!s]&!+|t$Q@Y!#6@+xQ!s<'!sW/!&h',Q1DQ:Fp+01!,De$!v~+p!+#\$!w$,!s7&!w&'!s5/!w+-!s=,!w-2p+01!$G=$S@Z!v~&Z!sf&!v~+!sK,!w$2p+01F!sd&[!vx&[!vx3!sK,!vz/p!']O$!vo4!s>-!vq-p!'Zl$VO2!s0$!vh-!s@,!sP,I!vb,dQ!&7P-K!&7P+!vz$!$^1/W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!$_uMQ8@Q:j!}9$Q:kQ@RQ8_Q!&4g]?}!$Gf$:oQ!&3+-XQ?xQ!#BK$1!#BK1Q:uQ!&0T1!#D_C:y!#DD,!#CQ%@\fyQ:|!#CQ3Q:~Q;0Q!&-[I!#Kk17z!#K[&?oQ?rO4S@!+i99?s!#;@&S@^!#Ga/!$ob%!#=r%!#H~&:|!#H~4!&-[@!vb$!u\9Q;9Q!&'L'!sI$;C!v#5;EQ;FQ!&$H:!uO5!u>2:y!u>4S@_fzf0!u@;LQ!&#R$!%~z&!%~e=Z!#AfPG!#A4&!#:r+`!#:r/!#=K1v!#AH%aO2O2!#;4%Q!#>x1@B!#Qa'@b!xt0!$e}%O4S@c!#PX:@!&w06@a!#6'+!tH$!#:z0?p!#@//v!tk%u!tk%A!ut7!#<#14!#<#/!#Ns03k!$cf&O4S@d!z5$|Q24f{Q26fz!#?g6e!w@FD!#B=&Q<v!uE$S@f!uH07z!u94!y_2!te-gO4S@!#^Q3!wE2:y!};-!v3E2O2S@i!#SE-!$l//3k!#Up,@!%~i$@kf{Q;[fzQ26fy!#Om0!$RH,;\Q?v!%~A$@l!t@$Z!%~A1@!%H&%@mO2S@!%M+0DQ?u!#eV+;`Q!sF+!%~/3?!&[K$O2S@o!#eV'?vO2S@pQ5zQ?uQ@1!#dm3:iQ@!$wp$O2Q@oO!%~/4@p!%Mr&!sE/@l!s5&!%M]$!uY%3S@qQ;e!ug'!t9+@qQ@o!#dm2ZQ@eQ!vc%B!vc2Q;jQ!%{A1!x_D!x=%@n!#[Y+?oQ!wq%f{Q;m!wn4Q;oQ;pQ!%yVI!#3117z!~o-!~?@!{X+r!{X084!{X-!|x+;m!|x5!%yV0@i!%yV$@!%EH'!%$$0fxQ@mQ!%y52;xQ;zf0fz!%wD?xO2S@s!yy$!$uh%@H!sD$!#6o&\!#6oC!#Jw1!#6P1x!#6P%tO2S@u!#Ml%!#K<$!#Jd$v!ve:?!#5~6t!#5~2{!#3F/!#K:&@s!#Jx%S@w!#J{$!#J0'24!#J04!#5/'!#^>F|!#RX&!#RU&!tN07z!#L@3!xt2!#Kl'O4S@!#@O3!#N1184!#9{9!s+&!#5%17!#86/<y!#^M/k!#:>-z!v,$}Q;mf|Q26f{!#4{5!#~I-[!%wD7y!%fz$@{!%wD&@|!#~l+[fyQ1jQ@{!#~k%h!%wD6<6Q<7f0f{!%t`?[!$#55[!%t`'!tC$!%t`0\Q@!#`]&!w&D!#<I-zO2S@}O2S@~!~K/!vL<Q<=Q!%r51!t>PwO2SA0!#?Q/!t;+<D!wa4SA1Q<GQ<HQ!%p:3{!$:Z%@}Q<KO3SA2!$#G%A0Q1!%p+J!#U%Nf{O2O2SA3!{W-!|t%O5f~Q<N!|v$O5SA4f|!#~p3A1O2SA5!#~p%{!#^~$!yc$A!,||,A0O1SA7!%ov0A0QA2fPQ!%ov3A!{e%7fQA2QA6Q1]QA6!%ov3A!$h7,!#;w$@}!%ov2A6O2SA8Q4xQ@}!%ov-z!%ov&A9Q<U!s5$!%oq%!%of-A5!$$q0\!$$q$A2Q!$$q$A4!$$q1\!u$$8Q40QA9!%of1Q<WQA0!%oa$A!-,^$!#?4%@u!#>v&SA;!$V<2w!%n[&A<Q!sD7!%oa%A=QA!$w+$:QA=O2QA<Q!%o\$w!$VZ6!zj$!t#'>Q4v!t6'!#>5&A>QA=!#>q+A:!s5&!$J0$!u>%3SA?Q<_!uL'!sb,?QA=!#>q2]Q@M!z\B!#82-SA@O4f~Q<D!#851Q<dQ!%mH1!#9q$!sW'f!#8f3Q<hQ<iQ!%k]I@9!#8A,;Q84!#d|&@>Q@C!#>l;E!#`/'AA!~]$I!#;c%LO4SAB!#aG&<f!#aG4!$N+0@s!%k`$@u!#>d&<qQ!%i4-^!#MQPyQ9t!#h9%oQ@BO!#a_,!#=22]fz!#=|$ACO2SADO2Q=z!ur$!sM$!tK$O2SA!,2w&!u`%!sr&G!#Md&O4O4SAFQ!#g,@!#iv%SA!#M^6AC!#>^+SAHO2SAIO2Q?s!#<~/;Q@~!#C#$AJ!wf%!t88!#<H/!%4$0!#>503k!#iC,AKO!#fD%AQ2!#fL&6f~!#?U4!t]'D!zD$!xX=Q=6Q!%fj1!#jK:@EQ=8!#ir$!ya2!t+'=:!y^4Q=<Q==Q!%do=!w[;AGQ84!v|+!vk'!ux/=:!ux8!%du@@=!%V,$A!wG%Z!$4#1ACQ=AO2SAMO2SAN!#MR1@<!#MR+=DQ!sF+!$4&3@<!%bC&AO!#MR'@=O2SAPQ5zQ@<Q5{Q@<!%bC@!%E;4]Q=G!'qqI9f5Q:_!%b>y7!%b>f!'pq$:cO!%b>H!$I]E!'s14!%_N$!%_PYV!s+$PSAQ!wa7`f5Q=K!#fI$8IQ!%F0$!#h'%^Q1\!%_G&6dQ1^f3f5!sA+]f5f6O2!-;U$!$J=,5!#5?%R!#h+$AR!%_hD!&v}C!%_t%A!#|0$f}!#|2,|f~f{f1f>fqfsftO;!#GK/!$:x7AP!%_x&AO!$:x5APQ!%_m%!sE/AL!s5&!$6M$!}8%3SATQ8N!}F'!#=>+TQAO!#=>2_!#9TO:0Q:!%B;%@AQ@G!#7,-!#x/2]f{!w;&U!#OZ'!#9Q-_O2SAV!#4G2!#{f%!#8E/!#TF%!#7N$W!#9_A!#;D%SAX!#9_6!#ql$SA!,mk&SAZO2!#;m4A3!#bT$A[O4QA!,G?7!#9_1V!#9_/!#7q&!sR&k!#;r+SA\!s,%!#p{%2!#9j&6!#6p%!#JR+^!#9h1!#7u==8!#7uSQ=aQ!%]I1!t/>!ub%AN!#=+,!t78d!#9-6Q=fQ=gQ!%[a=!xD;AXQ84!we+!wT'!va%!v^%!t@%!v^6!$?P1AD!%[j$AN!%[j3ACQ1[!#?j&O2SA!'U<&1:QAZQ!%[`<AHQA_!%[`%A!#uy1!z%$!#uw&AYO2!t2$!#y'&!#yq-!s;&!#yq5|!|N&!,Fm$SAa!#4k%!#hD$!#yq-!sI&!#yq5}!sj&!+pz%Ac!#6#$Ac!#yq3!sI&!%[`2~!sg&!+US$!#yn1!s<'!#yn4@!s]&!&cz$QAe!#yn-!s<'1!#zG0|O!#yn+!%UM0uQ!%VZ$p+01D!%V]aAMQ=xQAC!t11AQQ!#7o&~!#7o,}!uB$f|f1f?frftfu!#7r3!#6]'IQAN!#_u'A!#7e$!#_u&a!#6eO=VQ<v!#6e%:Q@?O4Q!#6$'!#5-1AbO2!}K&!#6[-aO!$YX63K!#7e&SAf!#7h7!#^Z%!ss$!#6fAx!to%!#6c5!y_&!{Q&2Q@;!#6D-!#Ix0f!+VX$?p!u61`O2SAg!tH9!#6v/Y!#6v/!#7o03k!#sE&!s$%!yT$!#6p%C!#38%B!#IW5!wfD<y!uu+@F!uU@QA`!uV/!uI2AX!#Nc7!u'-SAh!#5p9fQ84!#<p?f|!#<e'SAi!yY/!s+0!vn2X!#:f0!#<y/3k!#<y+SAj!vq'C!#7'%B!vq&A!#br6!#?V&`!{o8!u\>!yv6`!yv3!u|&!u\'!ti%SAk!xW&4!tl;!#gg&AlQ!#<~&!#9F9Q>8!%S?$QA^Q>>Q>?Q!%S'4!t?&f0!t>;!#{}&>BQ24Q!%RU%Q!%RP'`QAlQA!&gL$tQA^!%RP2AU!%RP5!s-$c!s-:!%RB,@!+s_$!%RB@Y!#mLDf!#z~:Q=s!wT$!#p:,g!#Y5;B!xF6!%m-'!xF'!#j#0!$Oz0fu!sI$!#sF524!#x64!~8-@_fzQ;B!$$b4!%R5xe!st%!s2-!s++012!$T;&?J!%Q[-!$ue-?M!%R;09RQ!$tW,?O!s^0!$t?,?P!s^1?HQ!$n{,?S!s^&!$H8&?!%S+%!s4&V!$G#-!s:&T!s:$SAm!s7'X!$Gv,g03;U!$n9+AmQ6kQ6lQ?ZQ6OQ9pQ?YO2!$G$/RQ!'`4:!&le@o!$iY+!&l_0!z$,9}Q!'^k1:A!&F2&Q9JQ:B!#6[$fsQ?B!'^65!#>X/g03<7!'c7%!#Q4%q!s0'!s;-Q1[!'[`&An!#Pf0Q:F!'\w%!'Yi+s!$;D-!s_&O2QAn!#DJ/!s?&!'Yb2!'\&%Ao!#D>%!'k$$!#D>,!sH&!'Yb2!'\%%Ap!#D2%p!'Yb3!sH%!'Yb/!'gc&!'Yb/v!sN3[!$WD%fw!sM+5dg03<h!$W]&AqeQAq!+Lw865!#YnG!+}[+9O4f3Q!,2j-!&:1]:b!'R:$ArQ6JQ8F!#Y'f8EQ6AQAr!srIg03>W!u5_!,0h%!#ZC,!#[dE!'xa&!&>~E!,2`,?!+M{Z!xi06OQ;y!#Zw%!+q'$1^f3Q8HO2Q!-le'2f3O2f4O!&;c'!sR$f!~[%1^Q1bf4O2f7!#ZQ1!#Z]BPf0Q:efxfwfyf9fDfjfm!$WP&Q:e!#7F$!$A`-!#Jl5i2f6__sat!$A9$!-93$;!$AG%!#8BA!#9@9!sJ%!#9@/!s-1!s+$!%dU;!s|:M!s|+!#Kx%i2g4HDR!st%g!st'012gi2h4HDR!-UI$h!%bx$n201100001012!s/$00i2i4HDR!#Mh$i!sh-ii2j4HDRa!s4$j!sh?k4HDR!'Rm$k!uH-k!-JH%o!#?n11v!-H90!#>v/!-_^$|O2SA!#?$/fg!-60+AsO2Q2B!-HR+!#9G+O!sU'!-`Z%~!-iv4OOfRQ24fQQ26fP!#?>81v!-Qu<!-oF0Q1]fN!tC'!-`Z%~!tA3fROOfQQ2:fPQ26fO!#@7/i2l3_H!%gG$li2m2_H!s2$m!w9+0!w93!sF$;i2n3AZ!s3%n!sSEo3AL!}t%o!sS?!ym%p2R!-\5$pi2q4RIMG!s4$qi2r2DJ!s2$ri2s3SB!t{%si2t3SB!t;%ti2u2MS!s2$ui2v2ND!s2$vi2w2HI!s2$wi2x2!t^&xi2y2A!%j;$yi2z3HDR!s3$zi2{3I6!#K>${i2|3I3!#HE$|i2}3idx!s3$}i2~6neede!+l8$~i302m!{a$30i312SB!s2$1i321!{6$!sl&4i332fc!s8$3i341F!s1$4i352t6!s2$5i362t5!s2$6i372t!t\$37i382t!yI$38i393s11!s3$9i3:3s1!v$$3:i3;2s9!s2$;i3<2s8!s2$<i3=2s7!s2$=i3>2s!t0%>i3?2s!t0%?i3@2s!t0%@i3A2a!sV%Ai3B2a!tl%Bi3C2a!sb%Ci3D2a!sb%Di3E2a!sb%Ei3F2a!ug$3Fi3G2a!tw%Gi3H2a!tv%Hi3I2!-az$3Ii3J2s!s>%Ji3K2t!sb%Ki3L2t!sJ%Li3M2t!sJ%Mi3N2tp!s2$Ni3O2g!s2%Oi3P2s!s2%Pi3Q2r!wA%Qi3R3RN!yg$3Ro").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition wpiece_ok (iv : Z * Z) : Prop := AIMG_HI <= fst iv \/ (0x1aba48 <= fst iv /\ snd iv <= 0x5fba90).

Lemma disjoint_img2 : forall W A n, Forall wpiece_ok W -> 0 <= n ->
  (A + n <= 0x1aba48 \/ (0x5fba90 <= A /\ A + n <= AIMG_HI)) -> disjoint_from W A n.
Proof.
  intros W A n HW Hn HA. unfold wpiece_ok, AIMG_HI in *. induction HW as [|[lo hi] W H1 H2 IH]; cbn in *; [exact I|]. split; [lia| exact IH].
Qed.

Lemma poison_cells_frame2 : forall m m' W,
  poison_cells m -> munch W m m' -> wmono bsegs m m' -> Forall wpiece_ok W -> poison_cells m'.
Proof.
  intros m m' W PC MU WM HW. unfold poison_cells in *. destruct PC as (P1 & P2 & P3 & P4 & P5 & P6 & P7).
  repeat lazymatch goal with |- _ /\ _ => split end;
    (eapply rw_cells_transport; [eassumption | exact MU | exact WM | apply disjoint_img2; [exact HW| cbn; lia| cbn; unfold AIMG_HI; lia]]).
Qed.

Lemma premap_cells_frame2 : forall m m' W,
  premap_cells m -> munch W m m' -> wmono bsegs m m' -> Forall wpiece_ok W -> premap_cells m'.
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
             F (Z_to_bv 64 0x3d6a4) fc None m' (seg_rom bsegs)
    /\ fp_le RNG RNG'
    /\ munch (allocBC_WS L sp a ms) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp + -128)
    /\ 0 < id < 2^31
    /\ rw_cells bsegs m' (a + 6128) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 (hdr_b1_mid 0)); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 id)]
       (* [comment removed for export] *)
    /\ fill_at m' (shad a + 512) 256 0xfa
    /\ rw_cells bsegs m' (shad UB) [CB (Z.to_nat (shlen (n - n mod 8))) (repeat (Z_to_bv 8 0) (Z.to_nat (shlen (n - n mod 8))))]
    /\ (n mod 8 <> 0 -> rw_cells bsegs m' (shad UB + shlen (n - n mod 8)) [C1 (Z_to_bv 8 (n mod 8))])
    /\ fill_at m' (shad UB + granules n) (ms / 8 - 768 - granules n) 0xfa
    /\ ADEPOT DI L m' /\ poison_cells m' /\ premap_cells m'.

Lemma allocBC_sec : forall (L : alayout) RNG (R : Type) (k : AM R) (Q : R -> footprint -> machine_state -> Prop)
    sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (n S t a ms idx SB lo sz pc : Z) (tb : list word) (tr : list Z) (fr0 : list byte)
    (ra0 s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v : word),
  let AB := a + 4096 in let UB := a + 6144 in let size := needed_size n in
  stk bsegs m lo (bv_unsigned sp + -128) -> ATOP <= lo -> lo <= bv_unsigned sp + -128 - ADEPOT_STACK ->
  mem_inv bsegs m ->
  tp = Z_to_bv 64 ATP ->
  1 <= n <= AREQMAX -> is_primary n = false -> ms = sec_map_size n ->
  (* [comment removed for export] *)
  a mod 4096 = 0 -> ablk a (a + ms) -> a + ms <= ATOP ->
  (a + ms <= SB \/ SB + 137438953472 <= a) -> 0 <= SB -> SB + 137438953472 <= ATOP ->
  (a + ms <= t \/ t + 4096 <= a) -> (a + ms <= al_ctx L \/ al_ctx L + 65536 <= a) ->
  (a + ms <= al_nodes L \/ al_nodes L + 1048576 <= a) -> (a + ms <= al_store L \/ al_store L + 8388608 <= a) ->
  (* [comment removed for export] *)
  rw_cells bsegs m (bv_unsigned sp + -128)
     [CB 8 fr0; C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 16); C8 s11v; C8 s10v; C8 s9v; C8 s8v; C8 s7v; C8 s6v; C8 s5v;
      C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra0] ->
  (* [comment removed for export] *)
  rw_cells bsegs m a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 idx)] ->
  rw_cells bsegs m (a + 6128) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ->
  rw_cells bsegs m (shad AB) [CB 256 (repeat (Z_to_bv 8 0) 256)] ->
  rw_cells bsegs m (shad UB) [CB (Z.to_nat (shlen (n - n mod 8))) (repeat (Z_to_bv 8 0) (Z.to_nat (shlen (n - n mod 8))))] ->
  (n mod 8 <> 0 -> rw_cells bsegs m (shad UB + shlen (n - n mod 8)) [C1 (Z_to_bv 8 0)]) ->
  (exists junk, rw_cells bsegs m (shad UB + granules n) [CB (Z.to_nat (ms / 8 - 768 - granules n)) junk]) ->
  (* [comment removed for export] *)
  poison_cells m -> premap_cells m -> (forall i, ARELRO_LO <= i < ARELRO_HI -> m (wa i) = None) ->
  rw_cells bsegs m 0xd73cd [C1 (Z_to_bv 8 1)] (* [comment removed for export] *) ->
  rw_cells bsegs m 0xd6538 [C8 (Z_to_bv 64 SB)] -> rw_cells bsegs m 0xd6558 [C8 (Z_to_bv 64 4096)] ->
  rw_cells bsegs m (al_ctx L + 8) [C4 (Z_to_bv 64 0)] -> rw_cells bsegs m t [C8 (Z_to_bv 64 (al_ctx L))] ->
  AIMG_HI <= al_ctx L -> al_ctx L + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP ->
  sclr t 4096 -> sclr (al_ctx L) 65536 -> sclr (al_nodes L) 1048576 -> sclr (al_store L) 8388608 ->
  (* [comment removed for export] *)
  rw_cells bsegs m S [C8 (Z_to_bv 64 (S + 16)); C8 (Z_to_bv 64 sz)] ->
  sz = 1 + Z.of_nat (length tr) -> sz <= 255 ->
  u64arr bsegs m (S + 16) tb -> length tb = 255%nat -> map bv_unsigned (firstn (Datatypes.S (length tr)) tb) = pc :: tr ->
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
                  t3' t4' t5' t6') F (Z_to_bv 64 0x3d6a4) fc None m' (seg_rom bsegs)) ->
     0 < id < 2^31 ->
     implS bsegs RNG' (aembed ATOP k) (epostF Q)
        (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0' t1' t2'
                  (Z_to_bv 64 (ms - 4096)) (Z_to_bv 64 n) a0' a1' a2' a3' a4' a5' a6' a7'
                  (Z_to_bv 64 AB) (Z_to_bv 64 size) (Z_to_bv 64 UB) (Z_to_bv 64 (a + 6128)) s6'
                  (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 (UB + n + 7)) (Z_to_bv 64 t) (Z_to_bv 64 1)
                  t3' t4' t5' t6') F (Z_to_bv 64 0x3d6a4) fc None m' (seg_rom bsegs))) ->
  implS bsegs RNG (aembed ATOP (poison0 UB (Z.land n (Z.lnot 7)) k)) (epostF Q)
    (MS (mkR (Z_to_bv 64 0x3d3f8) (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0 t1 t2
              (Z_to_bv 64 0) (Z_to_bv 64 n) (Z_to_bv 64 AB) a1 a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 8) (Z_to_bv 64 size) (Z_to_bv 64 (rz_size n)) (Z_to_bv 64 n)
              (Z_to_bv 64 AINSTANCE) (Z_to_bv 64 S) (Z_to_bv 64 (-8)) (Z_to_bv 64 7) (Z_to_bv 64 t) (Z_to_bv 64 1)
              t3 t4 t5 t6)
        F (Z_to_bv 64 0x3d3f8) fc None m (seg_rom bsegs)).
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
  assert (SG : shad (a + 4096) = shad a + 512 /\ shad (a + 6144) = shad a + 768 /\ 0x800c7e00 <= shad a /\ shad a + ms / 8 <= 0x10007fff8000
               /\ 0 <= shlen (n - n mod 8) <= granules n /\ granules n <= shlen (n - n mod 8) + 1 /\ 768 + granules n + 256 <= ms / 8
               /\ shlen (n - n mod 8) = (n - n mod 8) / 8 /\ granules n = (n + 7) / 8).
  { unfold granules. rewrite !shad_div, !shlen_div. unfold ASHOFF. clear -AAL ABND ABNDa ABNDb ABNDc ABNDd AHI N RSR NSE MSR MSM. Z.div_mod_to_equations. lia. }   (* [comment removed for export] *)
  destruct SG as (SG1 & SG2 & SG3 & SG4 & SG5 & SG6 & SG7 & SG8 & SG9).
  destruct (ablk_shad_int _ _ ALO ltac:(clear -AAL; Z.div_mod_to_equations; lia) ltac:(clear -MSB; lia)) as (kS & ASD & ASDa & ASDb & _ & _).   (* [comment removed for export] *)
  destruct (sclr_int _ _ SHN ltac:(clear -N0; unfold AIMG_HI in *; lia) ltac:(clear -N1; lia)) as (kN & NBND & NBNDa & NBNDb).   (* [comment removed for export] *)
  destruct (sclr_int _ _ SHS ltac:(clear -R0; unfold AIMG_HI in *; lia) ltac:(clear -R1; lia)) as (kR & SBND & SBNDa & SBNDb).
  pose proof (munch_refl (allocBC_WS L sp a ms) m) as MU. pose proof (wmono_refl bsegs m) as WM.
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
         assert (WM2 : wmono bsegs m0 mm) by (eapply wmono_trans; [exact WM| exact WMr]);
         clear MU WM; rename MU2 into MU; rename WM2 into WM end end.
  3,4: lazymatch type of MUp with munch ?W ?m0 ?m3 => lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         assert (MUp2 : munch W m0 mm) by (eapply munch_trans; [exact MUp| eapply munch_weaken; [| exact MUr]; unfold sub_fp; cbn [outside]; intros q Hq; clear -Hq SPR SG5 SG7; lia]);
         assert (WMp2 : wmono bsegs m0 mm) by (eapply wmono_trans; [exact WMp| exact WMr]);
         clear MUp WMp; rename MUp2 into MUp; rename WMp2 into WMp end end.
  3,4: xport HDR MUr WMr ltac:(clear -SPR CEIL LO ALO AHI MSB SG3 SG4 SG5 SG7 ALO1 ASD ASDa ASDb; dlia).
  3,4: xport SHL' MUr WMr ltac:(clear -SPR CEIL LO ALO AHI MSB SG3 SG4 SG5 SG7 ALO1 ASD ASDa ASDb; dlia).
  3,4: xport SHT' MUr WMr ltac:(clear -SPR CEIL LO ALO AHI MSB SG3 SG4 SG5 SG6 SG7 ALO1 ASD ASDa ASDb; dlia).
  3,4: xport PP MUr WMr ltac:(clear -SPR CEIL LO SG3; lia).
  4: xport SHP MUr WMr ltac:(clear -SPR CEIL LO ALO AHI MSB SG3 SG4 SG5 SG7 GLT ALO1 ASD ASDa ASDb; dlia).
  3,4: destruct PCr as (PC1' & PC2' & PC3' & PC4' & PC5' & PC6' & PC7').
  (* [comment removed for export] *)
  all: replace (ret_pc (Z_to_bv 64 0x3d610)) with (Z_to_bv 64 0x3d610 : word) by (symmetry; apply ret_pc_even; [clear; lia|reflexivity]).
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
       | |- rw_cells _ _ 0xd1390 _ => assumption
       | |- rw_cells _ _ 0xd9b78 _ => assumption
       | |- rw_cells _ _ 0xda860 _ => assumption
       | |- rw_cells _ _ 0xd93dc _ => assumption
       | |- rw_cells _ _ 0xd73cd _ => assumption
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
