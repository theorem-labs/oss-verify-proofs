(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode SysStep InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanCtrlProps AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg AProto ABase ABytes AKit AKit2. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AModelFacts APrimFacts. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import ASecFacts ADepot_iface ARep ARepFrame F_ammap F_apoison F_apoison0 APoisonR_iface F_aalloc2 F_aalloc2g.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import LiaTier0U.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_aalloc2s () := KReplay.lz_vm "#$aBC99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4LibA5ExecF9footprintI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z00!wHt3Lib4Step8rw_cellsC:!xSsUnpW5AsanW4AImg5asegs!x1>Z!wd/!vF24list02I!u~w5Cells4cell00K!t0~!t0$1C!{N@7Z_to_bv!v$B!yh35Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!wH@1!xu~W5ABase4ablk!ts<3add!sC<2le!{px8RunConst4ATOP!vy83and!}\/!w</or!}Xv!#5z,3rng!w^~!w^&8ablk_lin!t9~!t9&7AIMG_HI!xt=pow!vp~F4evtFI!#849?!s<2>Riscv!sE+=machine_state!#7By6MState2MS!t,x5Frame3mkR!wI=mul!sC=div!y=~!y=&9AINSTANCEK!#<-B2!vEt6Common8PropExec7seg_romI!#7?@0!ylK<MemImageType7Segment00C!t,;3app!#8%<of_natC!#:[|:cells_size!xg~W6ABytes<!#?|&_app!xI{7RunDraw:atop_rangeI4!w#&9micromega:ZM!s1';!w<%!tQ$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!zq=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op201K!uqA1!vX<8B!uJ&C!y%@CZ!sT$Checker_soundK!#By:!#I}<4bool!#LN-!sF81!tZA=!tZ0C!z?<4findC!ts78eq_ind_r!#<j~=evtF_step_acc!#N%H9bvmap_setK!#P4C!#H/AD!#H/%_obligation_1K!tTH4tree02!sSO1!#:XC!y'>pro!#EJ4!#8`,nat!yJ?!se$!tO=!se$2!sEA1C!#AZZemory_access!#BGY>!#BG&resul!#<IM!t[3!tT%_report!#Hy{StepF<lift!u#&F!v[ZCinterp_eff!v_&es!|5A3Sem4exec!zYA5Instr5instr06!sRHmsize04K!tMEcor!{U$!xYh!sn[!xY21!#DD~pExec6v_addi!#3y@9bv_signedI!vfJ0!}-[ov_read_bytes!tdA:bv_extract!#_>?!~bL6BvBase@le!tM%_to_word!tUA6b!va$!ugZ@range_meets_vvar!z?j3!snj2!#Ha}6c!xT%!t0w3Mem3le8!t'|8load_u64!#ca|@!#Jc'!{y$!#M5~s7cell!t1~lls5csize!wW|2wa!}_A;bv_un!#4v$!w{}D!t1'_!#C-&!~{>!#BP1sext!#8@~pExec9b_add!t9$!#7JY!#Fy&!#=o$!#?s}9stepF_gen!tyZ:fetch_word!#KaA2!t0Z8is_ecallI!#@HL0!x}BDecodeC:d!s-$_any!u3,5Lists7ListDef6Forall!#7Lu!#L^,6acc_in!xW~F=rng_acc_litZ'!#Q673and01!#O\75proj1!#`z<leb!#\g<leb_le!w#C1!#HB~<sf_!#Pb'!#G$M5!sRG;branch_cond05!#47H6bv_ltu!#5{w8!ui$ast8sf_cong1!t5~ast<sf_!uy&pc!yp84True!yq:6!#VO$!yr>tb!u6x7ZBridgeBinr64!#:V'_lit!t>~ge6zr_litK!#a~L2!#]`C5Psatz06!sOK2!tLN1!#cL?3!sD@1!#cLE8!sJF5!sJF3!#`~H!sMJ5!#b?D7!#y{=t!#5e=tb_ltI!#5eA0!}j~ast?sf_install_load!t<~!t<&load8_direct!t<~ast=sf_addr_ztobv!#cL;trans!tX~ast6!tX$4!t3~ast7sf_refl!#<-~Aeff_fp!x3$_intro!#[5D3eff!#=l~pF;sf_acc_conv!#=kM8!sRHaluop01!#=8~!#=8+T!#`KD5alu64!$0h?3!t{t!#LH28alu!#]d$!t8~!t8$5v_a!#>T=4land!x6N:!u#~!u#%7!v9$!tcJ!zG%:!#E4S2!#~:;4negb!#ERLeqb!z1E2w!$88<3eq!#Bu~ge9zr_land_l!#tU'4Bool!s'$=negb_true_iff!#8173no!#<s<7eqb_neq!s`89False!#Ek?7div_mo!sG==mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#CgM3!#DdJ4!#AJ=3Pol!#CuG7!#B7D5!$;J75!w]$!$?c=3su!zQ~dge>zb!zQ%mask_l!#5Z~!#5Z&sub!#5<M2!#5<~!#5<+subC3!#a>$7tactics<f_equal_help!xPE4!#BV~!#BV&1!#:C~!#:C'd!#cp}F!#cp6!$&Yu!#:j8!uPz!$?^%6w0_lit!$88~7F_ammap>!}k$align4096!#=8M3!#I1~!#I1$btgt!#GKy!$XL$evtF_done!#QI@ge!ym~!ym%6v_slli!tV=shiftl!#5GM!$Y=I4z!#le~!#le&8alu!uW$!ywN9!#D1S6!#AE5>negb_f!#@E$ff!$7>59SatDivModCZ_mod_nonneg!s,&!{Lx9LiaTuning9zify!zA$!#>^E6".
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::= lia3_u.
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
  rw_cells asegs m 0xd4fb8 [C8 (Z_to_bv 64 SB)] ->                         (* [comment removed for export] *)
  rw_cells asegs m 0xd4fd8 [C8 (Z_to_bv 64 4096)] ->                       (* [comment removed for export] *)
  rw_cells asegs m a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 needed); C8 (Z_to_bv 64 idx)] ->   (* [comment removed for export] *)
  a mod 4096 = 0 -> ablk a (a + ms) -> a + ms <= ATOP -> 0 <= needed <= ms -> 8192 <= ms -> 0 <= SB -> SB + 137438953472 <= ATOP ->
  (a + ms <= SB \/ SB + 137438953472 <= a) ->
  rng_aimg RNG -> rng RNG a 32 ->
  evtF asegs RNG (fun ms' =>
      ms' = MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 ((needed + 4095) / 4096 * 4096)) s1
                    (Z_to_bv 64 4096) (Z_to_bv 64 (needed + 4095)) (Z_to_bv 64 needed) a3 a4 a5 a6 a7
                    (Z_to_bv 64 (a + 4096)) s3 s4 s5 (Z_to_bv 64 AINSTANCE) s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0x3d59c) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (a + 4096)) s3 s4 s5 (Z_to_bv 64 AINSTANCE) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x3d50c) fc None m (seg_rom asegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_F_aalloc2s ()) [] "#/3<p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000g001VS10g0029S11g002WS12Q!s%1g003<S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%vg003aQ!tn$4MS1;!te$!t]&<O1S1=Q1:O2S1>Q10Q11Q!td%?O1S1@!sf%52S1A!sD'5!sa%BO1pB1000S1Cg005TS1DQ!s%-g0062S1Eg007US1Ff5g009<S1G!v<-;!s%'!s2/!s8+2!sA-!s+%!u,&HO1S1IO1!s$3S1JO1S1K!s<3Lg009ZS1Mg00::S1Ng00;\S1Og00=>S1PQ19f3O2O1S1Qg00=dS1RQ1NO1O3O4Q1EQ1Ff6Q!u16!s/%J!tW5SQ1MQ1NQ1OQ!t,$!sc1!s%+8!sV'T!s/'UO1S1VO2S1WO1S1XQ!tX+S1Y!t[+7f6!t/2f6O2O1!s;34!s;/Q!sD32!sD%!ua+!s$%4g00>DS1Z!x4%>^S1[f7Q1VO2g00?>S1\O3g00?\p,2rcf8g00ACS1]f8!tS$3g00A`S1^Q1]f9f7!s]$B<S1_!sV$O1!s7$C_S1`Q1^Q1\f7O2Q1^f7f8O2!s1$!vL'!v'$aO1S1bf9!s@&\f;!s0&]f<!vu:!s%Ya!wJ'c!x>3!s$?S1dO2Q!uS1D:S1e!tr&>f<O2f=!u&+=Q1dO2f>O2!sQ%TS1ff`!u?$cO1S1g!uJO!|O52Q!|,%h!u0E!s$%S1iO3Q1ffaf@!tI$!~]$j!x5$F4!xQ%AQ1]fAf?O2S1kf8O4Q!x&$g00G_S1lfAO2Q!x<+!s3-k!v6/!uv%!s;$GQ!#5[$m!uy$IIS1n!ul'!~A&o!s6$!uU+<O1S1p!u%&2S1qO2!s$%!t8'lfB!tR/!s3-]fBf@O2S1r!t[7rQ1mO2Q!sw'g00IfS1sQ1Ffdg00KGS1tQ1ZQ1tf0g00LNS1ug00MmS1vfdfcfbfaf`f_f^!|b%g00OLS1wg00OiS1x!vW$!uB1!s%;!up&yO1S1z!wl5{O1S1|O2S1}!}B$!s'$O2f\Q1W!#3j&}O2!~9&AO2fXfWfVfUfT!sE']fD!s\'SfRfQ!u%+PFO2S1~fPfOfNfMfLfKfJfIfHOOfG!#4o3!z3/!#5`1!s++!u7$S20!u6+2!uG2!s;%2O2S23fFg00R2S24Q1:O1S25fEg00RTS26Q1FO1O7O3i203ms'pB0120Q1uQ1v!wE/f]f\f[fZfY!un,fS!up,C!up'RfQfPQ1~!ua3fGOOfF!uc:!}&-2!u/$7O1S28O1S29!uJ02S2:fEQ25fDQ!u3,4f0!zd&D!zd/E!zd/EfCO2S2;!zd62;!zd1!sh,F!sh/FfDO2S2<!sh7<!sh/Q!{G%hQ!{B,!vo&hfgfffe!{@%!v&'wQ!{-%EQ!z>$2=!z>0`!z>,2=!z>+EO2!wV,!wL,H!s\'!wh$Q1~fT!zI%!z9,OOfKQ23fJQ25fI!vc-3!xi0!tv-!xq9!tC,G!tC'!{s&~!tA3fKOOfJQ2:fIQ25fH!x$6\fH!w1/IfGO2S2>!w17>!w11!sY'JfHO2S2?!sY7?!sY,!wb&l!wb5lfkfjfi!wj%!wb3I!wb&@!wb0d!wb-@!wb+IO2!vO,!vE,L!s\'!va$Q1~!|W/!vO%OOfOQ23fNQ25fM!wb<!tv-!wj9!tC,K!tC'!y?&~!tA3fOOOfNQ2:fMQ25fL!wb6]fLfJO2!#8,6]fMfKO2!v},fG!#Ax%OfN!#AE2NO2O1S2A!s>3LO2S2BO1S2C!sA3K!#BS6J!#B5;T=S2Dg00T]S2EO1Q1CQ1DQ2D!sP$!s-+1`Q1Ef4f3f2g00U\S2FQ1Nf1f0!#Ee$!sE$5!sG%O4!s3&Q1]f3g00V9S2Gg00VYS2Hf2!#4C$f1O4O2!#H~%2I!t0/f1!si%4f3Q1]f2Q2GQ2Hf!#4|%f0O4O2!t>+Q!tX%2f1O3O4S2J!sy%Q2J!sy&6!sN%!sy%6f5Q1]f4!sy&3!sy&2!tZ,g00X?!tV'f0O5f1n20010!s#$12!s-%0i213cs2!yz$1i223cs1!s3$2i231A!s1$3i241m!s1$4i254segs!s4$5S2KQ2DQ!w7>2IpB1121!s+$2!s+$3!s+$4!s+$5S2Lf0Q1F!#90$!x[1PO2S2MO1S2!yf'2A!xj/S2O!sY3M!y~%!sq'2C!sV1Qf1O6!vn%!tB'2O!#Ip'QQ1]fP!vq%Q2O!vr%Q2Q!wn%!s['Rf!#Ic3Q!tD%R!s>3O!zl3S2S!t<+RQ1]fQ!t<'S!t<&!u^,!s/%P!{S04!#4q%s!#4q4sfrfqfpfofnfm!#4q2P!#4q%T!#4q/k!#4q,TO2Q2M!#3]+!#3M+S!sU'bfaf`!s>'!#Nn7!#P+22UO2S2V!#974OOfVQ23fUQ25fT!#5C;!uH-!#7I0!#<52]fR!tt'af`f_Q2V!#@E4OOfUQ2:fTQ25fS!#5C2!wZ$Tf!#Pk2fS!xJ%W!wW'R!wW3!s_$UQ1]fT!x;&!sh2T!sh%X!s>3R!y41S2YO3!xt1!yg'2N!tC22KQ!|F'WQ1]fV!wW$6O1S2ZO2S2[!s_'W!t-/\Q2Y!{g1WQ2[Q2\!u=+WQ1]!s9$!zS%\!{i'Y!{i1XQ1]fWQ!t:%]!t:'!#SV-2^!sz+X!sz$]!sz'^!sz'\!{4+y!{45yfxfwfvfuftfs!{43V!{4&_!{40q!{4-_!#=#'VO2S2`!yV,!yH,Y!s_'!#>3$2V!#<>4OOf\Q23f[Q25fZ!ze<!ty-!zq9!tC,X!tC'!{'$Q2V!#=Y4OOf[Q2:fZQ25fY!ze8Z!u6%2Z!yA+1OQ2`!yd1a!wH+[!#=F%Z!sX%!zc8W!#4Y1!wk&aO4g00YoS2b!#>?%!#BT&!#Usj!#Nq:!sA/{!#3V&!#V<O!s$9!#@Y-S2d!uB$!s8'!uL~!uL&;Q!u:7S2eO1!s$QS2fO2O2S2gQ1DQ1Rg00[ZS2h!#<i$2hO1g00\FS2iQ1Df!ub$jg00\dS2kQ1D!sE$]BS2lg00]fS2m!s;'^QS2ng00_0S2oQ2og00_PS2pg00`0S2q!#]P$`[S2r!s1%a>S2s!tS$3O2S2tg00aaS2u!s9$!vn%h!u$%v!#]X%bDS2wQ!sf$!s+'tQ!sW%2ZO2O3S2x!s6&1m!s6%y!zF$bkS2zO7g00cKQ!u%&Q2pO2S2{g00cmf0f2g00d_S2|g00e9S2}g00eYS2~O2S30Q1ZQ!s9$f9f0f2O2Q2~O3dg00fe!t>$\!#B^%31i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#As$9!sr$Z!s+$]f0Q2vO2!};&0!#65$3!#G_$S33O!#AF$9f0f]O1i2:7__arith!s~$:i2;1H!s1$;!sx,[!sx/[!~g&m!v}&gDS34!sO%Q1]f\!sE,!s;$!~q$^f0!~`3Y!~`24i2<1z!uE$<f1!sp&vO2S35f0O6!so&]Q35!sp3X!sp3Q!#3D+!zn'Q!zi/Q2jQ!zU&Q2l!xH,nQ!zA$Q2pQ!z7$Q2xQ2wQ2xO4Q2zO7Q2{Q31!wg%!w[%!wR%!wJ332Q32!w--_O!s[%:!vv3]!vJ&!s0$!#5}6]O2S36O1S37!sA3[!#Ka31O1!z|$38eQ38g00gbQ1Fp+01@!#;83!s<$f~f}f|f{fzfy!#;;2\!#;;$39!#;;-S3:fw!#;>+39O2S3;!t_&\O2S3<!#:2+!#9|+_!se+=!#:G$Q2V!#B=4OOfbQ23faQ25f`!#;D;!u&-!#;P8!tF,^!tF+>!#;e$Q2V!#C[4OOS3?faQ2:f`Q25f_!tI,S3@Q1ug00iLS3AQ1=!#pS$j<S3B!s4$!#3v$<O1S3CO1S3Dg00j_S3E!sD-!#_81!#_S77O1S3F!#6k'3G!#6~33H!xL'IQ36g00kRS3JQ1:Q!s+@g00l?!#_q$3Kg00llS3LQ1:fbO2Q3KO4Q!s5%pO2S3M!s8/xO2S3N!sr'K!s<&j!s]&S3O!sP+!y>$P!tJ1!sV'm!sV+Q!s8&tO2S3R!sN3f!sN+SO4S3T!t'+~O2S3U!uU7!sa'n!sa+V!s8&vO2S3W!sN3h!sN+X!t++zO2S3Y!s~9k!sV+Z!s8&rO2S3[!sN3d!sN+\O4O4O4S3]Q25!w^=!s_'o!s_+^!s8&wO2S3_!sN3i!sN+`!u/+{O2S3a!s~9l!sV+b!s8&sO2S3c!sN3e!sN+d!u,%e!s?&}O2S3f!u1>Q3>!sb+g!s[&uO2S3h!t23g!sN+i!u2+yO2S3j!t#92V!sW+k!sU&qO2S3l!t#3c!sN+mO4S3n!wA%O5fa!~^'!#B:1;Q29O1S3oO1S3p!|f,!t,$r!~Y6sQ1Mg00mNS3t!|X%mnS3!u]$vg00nMS3w!ta$u!t@'LO2S3xg00nmS3yQ!s%7g00oLS3!#jr$3{O1S3|O1S3}O1S3~O1S40!sA$41O4S42!#BH$okS43O1O3S44Q2|Q1A!~0%45Q25O2Q34g0110S46g0128S47Q1t!sm%8g013?!uM'g014hQ1Fg0163!vF-4O1S49O2S4:g016ZS4;g017FS4<Q2~Q3IQ!#5F/pO1S4=O1S4>Q!#5A'3G!#4O$!sQ$1Q1hO1S4?Q1jQ3EQ!s/$O2O3S4@O5S4Ag0182S4BQ!#6y-O5O3f_O3O2S4CQ48Q1ZQ48f0g018[S4DQ!uO&g019cS4EQ1tQ1uQ!#7@&Q3I!#:%%^O2S4F!}8=!s+%mQ3l!#5H%jQ3ZO4S4GQ!{^,VQ3hQ3iO4S4H!zz'p+01@O2S4IQ3eO4S4J!~HC!#6R$S4KQ3NQ!#63$PQ3TO4S4LQ!#5/?Q3=!{J'4MQ3WQ!#4f$!#4\'kQ3[Q3\O4S4N!#4#%4OO5fbQ3r!#<33Q44!vv%P!#<=%4Q34!{<$1:jS4QQ2Vg01<RS4RQ4?Q4!u[$SO2Q1:!wL%Q46Q47Q3tg01=:S4TQ1CO2S4UO1S4V!ws$AQ2DQ1BO1S4W!sU$VO1S4Xg01=cS4YQ1Ff`f0Q!{A%ZQ4DQ4VQ4EQ4UQ3wQ!sx$Q4B!x=/g01>hS4[Q19g01?QS4\!s1&oS4]f0O!sq$^!xWC\!vH$K!v\&bO4!w?-^!vx'S4_!xT/AO2S4`Q4LO4!xQC!y[%S4a!y^'Q3fQ!yJ$4I!xN?!#@6'`!#@6&4!#=++_Q!#8<$a!x]-cQ!#7P$!#5@$S4cfcg01@oS4dQ19Q2:Q4:O3fb!|Y$faO4Q1MQ3vQ!#4V&f1!wC$Q1RQ!#3V&eO3O2Q2}Q!wn$ATS4fQ1F!wl%3g01B\S4g!x8&hg01CdS4i!s6&jn!#f]&20000S4ki2=1xi2>2bsn10112=00021112>01Q47Q4U!~/$Q3t!x^'8f1Q!~8,Q!~3+4TQ1>f1f4i2?1ci2@6c_regsi2A7c_f!s1%B4c_pci2C6c_fcsri2D!sM$svn0112?00015012@12A12B12C12D!t%+3!sKC:f1f2!sKC@f1f1!sKB45f1f0!sK>f0!}a,f2O3O2i2E<access_valuei2F2m'n200112E00012112?12Fi2G6resulti2H4acc!wB&G!sK'E12HS4lQ4iQ!#8h,mQ4g!s6/ni2I1r!sa%I00031!sj&0Q4PO3i2J1bpB012J!#3@$!z}+Q2UQ4S!#ux$!#33-!~s'4WQ4XQ!~O>4cfcQ3r!zv-S4oQ!zY&4k!y`7lQ4mQ4n!t|<!tw-AQ4WO1S4pQ3LQ4Wg01DlQ37O1O2Q4p!t~;f0!t}04o!#6?%!|9%Q!|4$Q3x!|5$Q4hQ!{s3!u'Wi2K1o!u0$K!w%&36!vq-!|36!#6%,f0Q!#8LC!v9/2|!s{83s!#8x'qO2Q4[Q19Q4\!s+$]g01FNQ36O1O1O4g01Gk!s4%6Q!#8,$_!v1&4g01IM!s8%1L!#Qp%37!#ae,4rQ3zQ37Q41Q3xfY!#@e&NO1Q3L!sU%O2S4sO2Q1Z!sA'g01K8Q!sb$O2Q4sO3eQ2|Q3uQ41!sO%!s1$g01L[!xR%!sG%1:g01N<Q1]Q1LQ2GQ3zO1O2O1S4t!t/&:!u1$tO3eO<O6!{C+g01OXS4uQ19Q2VO2S4v!{S&g01PBS4w!{e+6Q!#7,%Vg01R1S4xQ4?!vW$@O3O3g01R\S4yQ2V!#<P%3O6!xJ'CQ4qO3eg01TG!yp$@!t/$UL!s3$!#QT7Q3BQ1?!$3V,!#aI03H!#PQ34zQ3EQ1?Q4z!#Bi${Q4AQ49!wB'@O1S4|!wE$@Q4{O2S4}!v<%4|g01W2S4~Q1FQ2:O2Q4}O3dQ2|Q2}g01X4S50O2S51!#^0&1XTS52Q4{O1Q50!sR&1A!#?#$YTS53Q1DO2S54O1S55Q3LQ54Q3wQ!s?$!tg%O4O2S56!tR%55g01Z@S57!s{&6O3dO>O6g01[1S58Q3vg01[RS59!#C,$1Q42!#;2&g01]5S5!#CG$Q1gQ1iQ1LQ41Q1mfN!tj$!#a4$S5;Q30g01^_S5<Q1^!sS$LO2S5=!$#q&L!sP&>!s4$gQ1iO2S5?O2S5@g01_:S5A!u~+_US5B!sk'Q2~O3S5CQ5=!#|^%5=Q5C!#|1&1`2S5D!sS+30Q5CdO4Q!su'Q5BQ5>Q5?!sp+EQ5@!sp'@Q5E!s2'D!sN+30Q5E!#>u$:g01`RS5FQ43Q!vD+O2!vb$a3S5G!#[v9!#@S4!#GP2!#F/$;O2Q3iO4!#A1%e!#Ar:4!#Fa':O2!#G<+!sH%!#V#%Q3<O2Q3S!st$!#GO14M!#Ay&WO2S5H!#GA'!#G0&!#\8A!sr&!#TU-eQ!#RP2!#R7%Q36!uL&Q3jQ!#Pw&S5IfaQ!#PF3!}K=!s5;!s//2!s/-;Q3CO1S5JO1S5!#{/,S5L!~73!s$3S5M!~G&5M!~G$5Ng01b\S5Og01cH!#O30;Q14!s\%PO1S5Q!#O8+!t8$!#O8&=Q3D!sA-K!#OS0IO1S5R!#Sz0y!t^,SQ3EQ5RQ5S!t^%TO4S5UQ49Q1uQ!vh$2}!#7K$d:S5VQ19Q3>Q36O3S5W!#T~6!vK-27O1S5XO1S5Y!t<%Z!tG,[O2S5\!sh4;Q!#UX,5]O2S5^!#FK15_!#Ui3Q2|Q!#5v'5NO2S5`!#5v&Q!#5q$3rO2Q5`O3dQ!#5a&Q52Q5N!#5\-!#5D4!v&$!#5D$a!#5D&Q57!s^&aO3dg01dgS5b!{d$D!#>=&!{s%!#Q:,!#Pb4!|9+4FO2!|66f0!|552i2L1y!|:$L!w`%Q5W!#:|%3rQ4xQ5RQ19Q5TO3O3!s?-:O3!ve-101Q5_g01fNS5cQ5WQ3qQ5[Q5]Q49!x}$T!#6w%!wn%d!s4']O2O9O4g01h9S5eQ5WQ2}!#9b$f0O2S5f!vy'!yA%=Q4FO3f0O3!t|$!sA-!#My'aQ1VO2S5gO2S5!#{g%f`O2S5i!s`&1s!#5S%D!#5SC!s+0iQ3h!#Nr%fQ3^!#PR-BO2S5!#^#4!#QB$S5k!#On5|O2S5lO2O2Q3Z!#5Q$!st'DO2S5m!tQ7KQ3c!sz&nQ3aQ3Q!#Q2-4K!#P\&O4S5o!#R-DR!sr&p!tn1wQ1xQ5l!#l~-O2Q3VO4Q4`!t:'a!sZ&5i!#8#%!u8/CO2S5q!tD:!v%1c!wv&r!t3%KO4Q5H!#Tj2k!#Tj&!{3&fQ23feQ25fd!#mU8!ul<!s+%S!ur'Q3P!uO6N!uG'!u:25k!#VV-4_!sJ$!w&+5oQ!xr3!uj:b!uj&s!uj,!sH-faO2S5t!y/&!#:L,k!#]>&!u|&e!}i%f1Q5\Q!#5-2fdQ25fc!$'m-i2M2K0pB112Mf1!|M04!$4`%f_!#7^$uQ2~O3g01hUS5vQ1DQ!#G@$5hO2S5w!#uX%2}g01i1S5xf0!sG'tO2S5yO2S5z!sj$!#x6%0Q5gg01iNS5{!s1%k>S5|Q5g!#wj/p-0!t&$!s%%MQ2hg01lbS5}g01mNS5~Q1Dg01n7S6!sP$3}O2S61Q!s?$Q!s:&{O2S62!s:1y!#J%%S63!s9'zO2S64O3S65O3S66O3S67g01n`S68O2!#yC&O3!$%0+1oLS69!s}$!s+$!$%<$3O2S6:f3g01ojS6;Q1DO1O4f1!sF&2O2S6<O4!#z&&g020HS6=!#z/6g020lS6>!sB:1PS6?!sB7f5O6S6@!#{,A!$&-$4O2S6Ag0224S6B!$%X&fO2S6C!#{H%O7S6DQ24Q2oO1Q!ty9!t:B!$&F$\O2S6EQ6BQ2t!t&&S6F!t$gbO2!s}$!uJ%!$YC%2S6G!t5+H!t5a!$+p&6GO3Q6BQ6A!#~]'!s}'>!s}U!v'&!$,u0!~n$6IO3S6J!t3+!sl@Jg022[S6Kg023B!v5-oO2Q19O3S6L!x:-MO8!s$%!$$i@i2N4__x!$HE$Ni2O4__x!}z%Oi2P4__p!$,_$PS6N!}c1`f3Q1^f2!y_$O!$f6&!$NV&bf3!s0&]f3f4O2f5O!$Wz+Q1]f4!u{&OO2g023eS6PQ6OQ1nQ!$aO%8O1S6QO2S6RO!|`$S!#Lr$!s+8129!s+$N!s+$O!s+$PS6Tf0Q2d!$6W+fafcf1fJfWfYO8!$'B-!t1%U!#Th$2}Q5xQ5g!#5;&i!sD%VQ2~O3Q!#5w$5yQ!#5l&!sS$rf0O2S6W!#5\/faQ5{faQ5|fa!#5O:MQ2hQ5}!#4m0|O2S6X!s:'2Q64O3O3Q!#4V0S6Y!$-x'!#4T%!#4:$f!s6+<f2!s;'O4O4S6Z!$/G'!|2:!{J:!#4494O6!#41G<O2S6[!|d$!#3y&S6\O7S6]!}ki!{t&dO2S6^O3S6_!t;$[!t;+`!t6C!#4T->!sH<!t[@tQ6KQ!}>-!}9G!}1%!|s%!y+-`f2Q1^f1!#7N%aO2S6b!|_&1!$mu$!zR$c!}/&!s3$d!$al+3O2S6eQ6Pf3Q!|O%!|FFP!|=3cf1fVfWO6!|95f!|90sf!tp$g!|0%!u:'!sG+f1!|+%h!sF%6Pf2f1!$WT'6iQ6P!sI%!sX,!sG$S6j!#X^$6k!#XO%6k!uJ$f!uG+g024A!sc%!$VX8!vy$4i2Q1n!s1$QS6l!tp&6i!$UY,QS6mf0Q1]fd!#4I%nfcf!|u$oQ6PQ6nfcO2Q58Q3v!#Y[%GO1Q!#~j2SO2S6p!#uc$6qQ1RQ3vO1S6rQ!#];$G!#];&S!#];%UQ5;Q30Q!#]'+!si$s!#]'&S!#]'$6tQ5?O2S6u!#[|/!sV&!vD&vQ6s!vG'sQ6v!#[|+!sN'30Q6v!#\i2!t&&!sk&wQ6u!sk'uQ6w!sk,!sN'30Q6w!$,2$6xO:Q5F!v20!#\g$24aS6y!vK1!#te$6qQ6rO3S6zO3Q!#]2'H!#N]PZQ3j!#J^%jQ5nO4S6{!#KX+FO2S6|!#Hf3W!#Lp$6}!#Hq2d!#N`$6~!#Hq$^!#LN0HO2S70!#Ib9_!sz%71Q4IQ4aO4Q!#O3'5p!#Nt&O4S72!#N`DN!sr&3!#N`56~!#N`15k!tr/EO2S74!sx4!#Qy$S75!#K9/d!#OI'!si/GO2S76!ti:!vN1g!|1%77O2S78!#LD%S79Q5HQ4K!#Ma/!#M['S7:O4S7;O4O4fjQ23fiQ25fh!#O94S7<!vE=!s+%O!vK'Q4`!v$$S7=Q!uv+75!#OP&S7>O4Q!uL26}Q3U!tv25n!tv'O4S7?O4S7@!wu,72Q!ye3!v8:f!v8&AO2S7B!v8+C!wF0eO2O2S7D!#VV$!#PU+k!$-0'7E!tW%FO4S7GfiQ5\fhQ25fg!#m>I1!$?HI!%,u&7H!s,%!%0B3S7!%-z47K!#bg%7KO2O3S7LQ4;Q!$2s%!#b33!sg$!sM$M!sD&!$2~-!t@$!#bQ%4?Q6Q!$2v%6Q!sZ%NO5S7O!#b2%!wT&!w`@7CQ5H!vx+!vg'PO4S7Q!$Yo+!#aj,!#b7+O2S7R!w-2O7S7S!#aY/7LO2S7T!#aY15\O2Q7TO3dS7U!#a\/7L!#a\&S7V!#a_8!uW$O4O2S7W!#a_-!sa$7W!sa$Xg025BS7YQ1F!tk'fg!#tK'Q!#tF'7NO3O3S7ZQ41Q4WQ4^!|e$>S7[Q1WQ!#bH$!$0k:7Mf!#5@66{!w,,6}!#^Q&S7\O4Q70Q!#53<73!}X,]Q74Q7>O4S7^!}J379!|00fO2S7_O2S7`!}_+7:!x9%aO4O5fj!up&5\Q4:O3S7bfiQ25O5S7cfh!$n?$012=!#e,%7SO2S7dg0270S7eQ1FfgQ1SQ1YQ3zQ1WQ7Zf`!#zL41X!}a%fg028^S7gQ7Z!s]$]Q1S!#yh+g02:JS7h!u@$Z!~l+Q4v!{-%2!s9,2U!s9'!#y&'7NO3Q!#yh$!sA$6S7ig02:hQ1SQ3z!#tt&\O2S7jO3O5S7kO:g02<MS7lQ7dO1O;g02>3S7m!#<]%HO1!xz$ZQ1:g02?aS7nQ7cO1i2R1v!v9$Rg02@IS7o!#<m$7ZQ6pQ41Q7i!$S_$:Q5e!sO%S7pO6!#=A-7<Q!|[$!|<4!#4D9!#4%7!#4\={!#3s-q!#4-4r!s95s!#4A&s!#3>$tg02B1S7ug02B]S7v!#p,,pO1S7w!#42,r!#ox;!tL$!#4M+1|!$@E&|!t5%xO4S7y!#4M/!{=0!#:41!#8{-|O2S7zO2S7{!#<z&76Q7?!|Y%7PO4!#4]5!#4c'YO1S7|O1S7}!u}+2S7~!#4m3!#4j0tO2S80!#4j17RO2Q80O3dS81!#4j0t!#4j'82!#4j9y!#4j&83!#4j/tO1Q83!sa$4g02CIS85!uu$!#oQ3!#3p>LQ1:f0O2S86!#3z$87!#3z+S88!#8Y,^!v^$;O4S89O4fjQ7~!#?J42i2S1t!{>$Sg02E0S8:Q7vQ1W!#6@,xO3O3S8;Q7zQ!~4%8;!~4-u!s/$WO2S8<g02EXS8=!#]#%!~I/1VQ!s>-g02F6S8>!t8$?!t2$Q4w!sK16S8?O5Q5e!$Bd&2G`S8@!tU$BO2S8A!v_$Z!v2$!t7%g02IGS8BQ1|Q77O2O2S8C!$5@/DQ7AQ!#WS$!z;+!sV$f0!sU%DQ!sX+<!$/}$!sL/Q7A!sM%EO2!uq&!tZ%FQ5{Q7AQ5|Q7A!#fVA!#X0,!#f<'XQ65!#W}5!#Wz2!#Wp&3Q6:O4f1!#Ww+!#WrC!#cY`6JQ6K!#Wh&HO2S8G!#aH3!#VJD!#W|[8GQ6^O3S8H!#bl9!#`sI!#V`,O!#Vf$S8I!#`[46aO2Q6P!#V_%VO2S8Jf3O2Q6!$n[$]f5!#YV$8Kf4O2Q!#_vU8Lf0Q2dfg!#Va,hf1f3fOfZ!#_v4!#V`$!zK28F!|r$8EO3e!sE3!z[&zO2S8M!sP78A!s5&8:g02IeS8N!|i&3S8Og02JQS8P!||'!tN+8OQ8EQ1:e!#Qf-I!#QfPbQ3Y!#Qf%qQ5pO4S8Q!#A:+71!#Jf2e!#8n$8R!#>i$K!#Ni0IO2S8SQ7^!#PbD!#S+$S8TQ!#Pb48R!#Pb2nO4!#6}/!#Kj%!#6p$!t/9!u-1h!yR&UO2S8!$ZS'8WQ5H!#R|13k!#R|&S8XO4S8YO4O4fkQ23fjQ25fi!#P$58Z!tT6!#9%17{!u&-!#8t$[Q25Q!#8c:!#@B<;!#@,0!#M`-;!#@Z25P!#?t,8\!#@/38]!s95^!#@B%8^O2O3S8_g02L:S8`Q8N!#@=,hO1S8a!#?z+!sq$!#@=+!#@X-!tG$!sA,!$1m'5QO2O3O4S8b!#@:/!v8%!vk/!#Ht$!s2&!#@@&8C!#V-+!#<R%O4S8cfj!#Mf5!#?w+S8dO2S8e!#<t3!#?z/8_O2S8f!#?z2~O2Q8fO3dS8g!#?z/8_!#?z+h!#?z8!u\$!#?z$i!#?z-!sa$8i!sa$jQ!#?uF!}\27{!}B'!}5&S8k!}898T!#]0'8lQ6|Q!#@F&!{N+8e!{N5!#K{$SQ8:Q!#4J%8O3Q8Cf0!#>U$!#4,,8ZQ!wG$!v}4!$9cH!#HX:!#VK?3CO1S8m!xJ%n!xU,o!{</pO1!s$AS8q!{_'q!{_%rQ5Og02LfS8s!zy&!{W0p!{<01\!sA-o!sA,!$9`/!u>$!tr,O1S8t!$9e%8t!tD%uO4S8v!{v&!vj$!$9e%2MXS8wg02N6S8xQ19Q8C!{O'\O2S8yO3O1S8z!#Hm9!vS1!s++!%RJ+!t^%{!v53|O2S8}!s{7;Q7|O1S8~!sS+90O2S91!$:=192!|zBrO2S93!|z28eO2Q93O3dS94!|z1r!|z+95!|z:v!|z'96!|z0rO1Q96!sa$7Q!$:A7!|J5!|9%!#7q'!#9S-!#>>%UO2O2S98!#e~+!|b-f0!|a;!$:O&8wQ!x@'g02NcS99O3O1!#VK%8e!$:d+8uO3O3S9:!sB-:O3S9;!$:j192Q5cQ8zQ8dQ8|Q90!$:e%8u!#Th%!xF$9!#H%$DQ!x#%=O9O4Q5eQ8z!w1$!$:Y&!tn+98Q!y}%!$:^0!sF+!v3/1]fj!#<f$9>!#A'$!s`,!$:^'M!#@?O4KQ3U!#@?$76Q73O4S9?!#?g+KO2S9@!s^1KQ3a!#>,$9A!#>U2i!#@]$9B!#?M$p!#@]0MO2S9C!tZ7KQ3P!sz&DQ74Q6}O4S9EQ8S!#6e+!#\N%O4S9F!#AFDf!su&G!#AF59B!#AF171!tu/JO2S9H!sx4!#C^$S9I!sx/fi!#B/'!si/LO2S9J!ti:!vQ1!$<@$S9!w1$L!#B$&9MQ5HQ75!#Bp/k!#n:&S9NO4S9O!{t$oQ23fnQ25fm!#B$59P!#F4E^!vN'Q6|!v'%!uv+9IQ7{!uV'!uI29AQ5m!ts273!ts'!wq%Q!wo3!xD2!~Y51]fk!v2&!$+A$9S!#om%O4Q!zK3!vs79RO2S9T!$>w,5p!#m4/k!#m-&O4S9U!s,%VfnQ!$<#&8}Q!#6p4WfmQ25fl!$<&0T2K!%P5$T!$<&'!}q;i!uK&X!}q-S9Y!#{r$7jQ!%25%\!#LN%8yO2S9ZO3S9[dS9\Q9[!#U=%9!sO%!t;&g02OHS9!#WU'!tC-!yj%^!vc%_f0O2O1!$-7-1Q1\!#a:$!u/'!sm+!w:$1\!sX+!$/5%9_!tI/Q9]f0!sL/!s~%S9`f0Q9^Q5{Q9^g02OeS9a!t_%Q5|Q1|!%6`1!%6]1!#UO%!#UM+!$6N\!$+]$|O2S9b!$6@G9b!$'c1!#S{:!$4T,|!#SX%|!$&a%f0!#RA0S9cQ5A!sT&9K!sT%9K!sT$Q5!v4$!v-08IQ!#SI&m!#SI,nf1f9fUf`!#SI2S9dO3O4!#R$&!x8+9^!x01A!sD0!zV+m!zV&e!x`&S9f!sY'!sV%!sS/n!sS&g!sS+hQ50O3!#~|%!sW&f!s:$S9i!t@-h!y:+!$'V%QLS9jQ9fO1f0O4Q9iQ!$,#19]!$+\%50O3g02QmS9k!|5%!%\g%!&#_&9lQ!s@+!%^[$1!sj,2f1!sj&S9m!tv&9m!sW,3f2!sq,g02RF!$,>CL!s+$=S9n!u&&9l!~c$L!s+$=S9of0!vR,o!vR&pO2S9q!%C;%!tN+Q!s9$O3O1g02RgS9r!#=b+R!#=bO75Q5m!#5J$9JQ9GO4S9s!#:2+PO2S9t!#6724`!#9g%u!#:72n!|G&vO2S9wO2Q8T!#;'0RO2S9x!#7685!#W6%9yQ9HQ9AO4S9z!sa,NO2S9{!#7k3!#?p$S9|!#9~&O4S9}O4S9~!#>-A5q!sa%:0!#>-6v!#>-19D!u>/OO2S:1!v74I!sx&2!#>-/nO2S:3O2!#Ab$:!v/0QO2S:!tu8!#>43q!y&%:6O2S:7!#>4&:8Q5HQ9IO4Q!#A^+k!#AG':9O4S::O4O4ftQ23fsQ25fr!#>45:;!yEE5p!vT'Q9@!v1$S:<Q!v#+:2Q7{!u\$O4Q!uL29uQ8S!tv$S:=!ty,9G!ty'O4S:>O4S:?!#>=3zQ!xg+9|!#>=8p!v;&@!#B},O4Q!z{3!vy7!sZ%!vl&AQ5H!zt$!#@G,k!#@A&S:BO4S:C!vl$sQ8}frQ25fq!#=v-f0!#<a%1[Q:@!$EL%8aO2S:DO!%Kf$ZQ1D!#;K$!#;D&:Eg02SFS:F!sZ$VO2!~J,1V!sP$S:GO1S:H!s<&:6Q1]!zj$VQ1x!s5$!zh$!tE$!s3'!#68,SgS:I!s@'Q6PQ1\!vP&J!#:5,[Q1]fr!s?&!%pl$S:L!sW%:!%rA&!sz+TNS:MQ!sN&!sz$!ty$2S:NQ1`!s7'!sz$s!sr&O!s-&PO2Q1^Q:P!#9e$!sz,U5S:QQ!sN&Q:G!u{'xQ1]ft!sd&!#bz&\!uW-U[S:SQ!sA'!s_,!tM$u!s_&!%gD%:T!#9t+xQ!s<'!sT+!~Y%S:U!s>+:Ffw!sa&!wG&fx!wF/fx!v:&Q1[!s2+!t2+:I!s:&Q!w31fy!t7&!v]&:V!s`&!s^'M!sH&Q!vo1fz!s^&W!vd&W!vd0Q:Q!sH&!v^/f{!vS3Q:S!s;'!vM-f|!s9$f|!vA-!s:&!sG&}!s3,!s%2!$Y]$2VAS:!$K$%g02VmS:Y!s1%WVQ1D!#u&+S:Z!$K\&~O2S:[O3!#r_+!$Kg'!sc$Q:ZQ63O3S:\!%uh$Q!t0'!sh&40O2S:]!s:&!sZ,X!sz,2!sh$!sc$5}Q65Q68!#33%!#sg@!$Yq$4O2!$L`-S:^!$Lz'!sG%5O2S:_f3!$M+-!#t5C!$ZX:X7!#F>UIQ2wQ6E!#E^&6S:!$Ka+!s`AGQ!%]E&g02X[S:a!sw&6[O3!#u>&2!w}+b!%XA$zO7O8!#uGC=!#HXXKQ6IO!$XtH!$MTII!$MT,!u+Z!voK!#wM$6GQ6IO3S:c!v}+Q!vx,AO3Q2t!vhN!t@@:b!xk0!tuJt!yH1!#y'Si2U4__x4!s4$Ui2V4__x5!s4$VS:dQ!#3#1:Gg02Y>S:e!#HS%:f!#Gw&!#6L'f5!$Q7$!#4T+JQ1`Q6dQ6Pf2!#5w1!se&Q!#yy$VO2!sm,6O2f3!sm-!t6%4!#<:%gQ:g!s?%!s+8!#zC6U!s+$VS:hf0f2f!%%B$f1f8f7f=f>fwO9!#Mz$i2W2r!#O6$Wi2X2q!s2%Xi2Y2H!#NF$Yi2Z2H!vu%Zi2[2H!w/%[i2\2H5!s2$\i2]2H4!s2$]!s+$Ii2^1q!s1$^i2_2H3!s2$_i2`2H2!s2$`i2a2H!x&%ai2b2H!tK%b!s+$;Q8Bg02Y[S:iQ:!%i3$!~1&jQ:@O2g02Z8S:kQ:@Q8a!#SyP!#SbK8aO2!ze+!#S0:^Q1\!sP$!#Rx0S:lO3O6O1O!uf%T!s=%!s2-T!s>1012T!#O>&YQ50O3!%;/%8@Q1W!#~P$:mQ1!$/a+8yO!%:P,1:Q8yO!%7W&!#EK'8<Q8MO!#Z3&!$#'&:m!s5&!#qZ$!t-%3S:nQ8P!t<'O6S:o!sV'nQ8y!#~|$S:p!#qx+MQ9PQ9VfnQ91!#\11!#z0Z!#n&,4=O1S:!$;A%S:!$;74:s!s95t!#qM%:!#p/$:uQ!#z%-!#qH-!sd$!$;88:!$;S%S:v!#z?27w!s?%wO4S:x!#z#/!#aFI8yO2S:y!#a+,!#`6%:z!%ex+!#rb,!#p?,:{O2S:|!#`<3!#p-/:uO2S:!%:='!#p-%91O2Q:}O3dS:~!#p-/:u!#p-';0!#p-8!u_$O4O2S;!%?3%!#p-$!sa$;1!sa$2!#z&G9?!#cm+9AQ7{!#jg&9CQ9FO4S;3!#Rl89G!#S>&S;!#fA086!#fA,!#g^':|!#g^4!#z8&!{5$!#z,3!{3$!wJ$!w$4!#z,w5KO1S;5!xK+;6!{--;7!{?1!s$5S;8!{Q&;8!zQ$;9Q5OQ!#ys7!st$!#ys8!tD$!#ys;!tm,O1S;:!#ys%;:!t?%;O4S;<!{j&!vX$!#tO2y!#g2&;=!{@4!~H-!#y=3;>O2S;?!sZ7!s`'5XO1S;@O1S;AO1S;B!sc,CO2S;D!#i[1;E!|EA;9O2S;F!|E2:|O2Q;F!{H$G!|E0;9!|E,H!|E9!v:$!|E%I!|E/!sa$;I!sa$J!#yM8!{m5!{\2:y!{\4S;Kfof0!{^;!#y54yQ!#y0/:|!#y0+;;!%4n,:|!%4n5S;LQ;EQ5cQ;=Q:{Q;>Q;C!#y,%;;!#xw%;>O2!s1'CO2O9S;M!#y&$!vi,0Q;=O3S;NdS;OQ;NQ5v!s>&2}!#ae+O!#aeO5k!#a3&!#Zk';P!#Zk/!#]J1k!#aG$;!$QM$!#[,$Q!#^w19|!#y>';R!#4u/!$:n%O4S;S!#we:!#_R0!#`L%;Q!#D<%!#`L&!#Zp09D!#`-/kO2O2S;TQ75!xh%{!uw7!#s71gO2!#s4,!#uW03k!$1W&O4S;UO4O4fqQ23fpQ25fo!#_c5;V!#|fEa!#b?&Q70!uH$S;W!uK07{!u94!{E2!te-XO4S;Y!{u4!wH1:y!#9?,!v3EeO2S;Z!v6-6}!yA%!v6+!#}$+;[!s,%\fp!|P%f0Q;?Q!#3g4]foQ25fn!#_L-!#C#%!$L9&[dS;^Q9L!$MP$;_Q1!$L91Q:iQ9e!#Y,$;`O2S;aO!$L709KQ1!$L70:if0!yX&S;bQ!sX+!$L70:i!sa$!sM&c!$L7'9LO2S;dQ5{Q9KQ9d!$EK3:iQ;!$rn$O2Q;c!$EK2!sE%8<!sE4;_!s5&8:g02]KS;e!up&3S;fg02^7S;g!v''!tC+;fQ;c!$E@2OQ;VQ!wH$;D!w+2!#E?Q2!#9u3!s/'7HO1S;!&g8,S;i!#:50O1S;j!s95k!#<v&k!#;]$lQ8`Q;e!#<v6j!$@%81GQ!t:$!#Ed8!tb$!t$$mO4S;n!#EK/!|$D!{^%;a!$-2+9CQ!{:%fp!#EE5!#<7+O2S;o!{:4!#;{0lO2S;p!#;{1;DO2Q;pO3dS;q!#;{0l!#;{+r!#;{9n!#;{'s!#;{/lO1Q;s!sa$t!#EBG!#8@17{!#7~,!#7N?!#4d'u!#4d/86!#4d,!#6+';o!#6+4!$@Q,;eQ;Z!{[$Q;a!#EJ%g02_`S;v!~#$!|V&O1S;wQ;wfmQ;!$e[$DQ1:!#Uj%;wO2S;x!&6{ltQ2wg02`=S;yQ!$U>%I!#[%'!#YN@S;z!#40&Df0Q:iQ1]!#4/%S;!#e~$O!&7G%S;|f0fo!&7J0O8!#3F-fmO2S;}Q;a!$&g%:Q:3!sD$!#>8&Q!#>8C!#r91!#=q1m!#=q%~O2S<0!#u4%!#rV$:>O4S<1!#K89y!#=G6!$yy29A!#:d-!#rT';}!#r:%S<2!#r=$!#qD'23!#qD4!#<M&<3!#@jEn!#yx&!#yu&!tN07{!#sZ3!{-2!#s'%O4O4S<!{l4!#uK186!#AD9!s+&!#<G1p!#?T03O!$4E-k!#A_,<!tP$frQ;ofqQ25fp!#;}5!%,@-P!%,@5]fn!&Bb$<6O2!%,G$<7Q!%,?'PfnQ1jQ<6!%,>%]!%,>%!|UN!$0nV2tQ6B!&@i-!sS@y!%@k6jO2!#eG+!}FC<8!sZ$`Q1^f0Q32!#p{$33!}N&j!zh%!}H&<9f0fp!}H2!%->0PO1O2O6Q!%-9-P!%-9'!w#$!#n[$!#=4&QQ<3!xR&!yfD!#FN-oO2S<:O2S<;!y{-!y0=!#T5<!#=l1;!s/1!s>'!&>E&S<<!#=\3<=!s95!$}9$?Q<>O2O3S<?!$}y2!#=r-!sg$!sM$@!sD7<!#=u+4?Q2ZQ!$pR$!&M<%<AO5S<B!#=p/!viPlO2S<C!#L%/!vf+!#=z2!#=}$AO1S<D!ue+2S<E!}?4S<F!#>,/<?O2S<G!#>,2oO2Q<GO3dS<H!#>,/<?!#>,'<I!#>,8!uk$O4O2S<J!#>,-!sa$<J!sa$KQ!$~00p!#QN%<:!$nn+<AO3S<LO3S<MQ41Q7[Q<CQ!$~#@<@!$~#'!$'SNfpO2O2S<N!#6g,!#8+$O5fs!tj&;o!$MA$<Ofr!$}&$<Pfq!$}&3<FO2S<QQ!$|}$p!$5i$!#5%$!&hR,<CO1S<S!%xs+Q3zQ<CQ<MfEQ!$}G3<!&#X$7gQ<MQ<RQ1]Q<R!$}?+!$r+%<M!#6D'!#J$%<:O2!zO%!$qw&<RO2S<TQ4y!w2$?!w+$Q4w!tr&O6S<Ug02``S<V!s:$!{?$!$}D&!u=%WO5O5O:Q7lQ<QO1O;Q!$}7'Q!$}7$<MQ1:Q7nQ<PO!%MB$RQ!$}$$Q!u8$TQ41Q<Uf0O6Q7pO6!#Md'bES<XQ<C!#j<$<YQ!#Md,<0!#MN&S<Z!&&u1fl!#j3%S<[Q!sD71|!sD%\Q<Z!#M[%<\O2Q<[g02clS<]Q1|fl!#K|$!vc2CO2!t++^Q4w!t;'!#LN&<^Q<\!#M<+<Y!s5&!$w%$!uC%3S<_g02e]S<`!uV'!sg,_Q<\!#M72RQ:;!{1B!#?o-S<aO4fsQ<E!#?r1!#MdB!#cj:!sM'!#ku'<b!#6N4!&^n3S<d!#6a&d!#5^$eQ8`Q7!#k<31GQ!sd$!#M7+!#6[/b!sA&:wO4S<f!#6E01Q25Q!uf&!#L]4!#5Y0g!#By3!#5V0eO2S<h!#5V1<EO2Q<hO3dS<i!#5V0e!#5V+j!#5V9f!#5V'k!#5V/eO1Q<k!sa$l!#jyHs!#Cx+9uQ86!$?{&9xQ9}!#L];0!$;$'<mQ:1Q:!#GB&:O4S<nO4ftQ<g!$<=4!#LR,7vQ;}!zv$Q<0!#jv&!|c%;^Q9!$~f$Q1!#X928=Q1U!w>%o!#X3/:!#st$!{V&;^f0!sh%!sM-!}K&o!#uH1:iQ9Z!#W3&<o!#W3,^!sz$!sl'eQ99g02gFS<pO6!#Nf%!tw%3S<qQ;g!u,'O6S<r!}0'qQ<o!#u]%<s!}3,S!#bzO6}Q74!#I6%CQ9|O4S<t!$?++!#K=2]fo!#L/$<uO2S<vO2Q9I!xF$!sM$!tN$O2S<w!{V'm!$@60!#c8$O4S<xO4S<yQ!$D[A!$GL$S<z!#Ll5<u!#Ll+S<{O2S<|O2Q9G!#K4-9uQ<;!#SG$<}!z=%!t88!t,/:KO2S<~!$@+&=0Q5!#LI23k!#r_'=!s'$2O4O4fuQ23ftQ25fs!#Mf5=!#En&!$GK$!{5;!#\2H!#5L:!s%'!#\&/=4!#5C3=5!s956!#5V%=6O2O3S=7!#\&/1m!#5;+!sd$!#qz8!t:$2O3Q;mO4S=8!#z40~!~W<!wH%<oO2S=9!$Io$!~_2!vM$!#Dn5!#Dq$@!u:%:!uG+2S=;!#303!#6@/=7O2S=<!#6@2gO2Q=<O3dS==!#6@/=7!#6@'=>!#6@8!uf$O4O2S=?!#6@-!sa$=?!sa$@!#6@;!{w;<zQ86!{@+!{/'!z3+=;!z35!#5h&<qQ<o!#5]08@Q9w!w0&!%4-4Q8B!|i$G!yt?!w@/!s%t!&tdT!s$ES=BO2S=CO2S=D!#i;2vQ!#i;18Bf0Q=BO2O2S=EQ!sX+!%6L39v!sM+F!#i;+wO2S=GQ5{Q9vQ5|Q9v!%6L=!%6O3:[Q67O3S=H!%6GG:f4Q!%tb-:^!$A8E!%g;O6O6Q6\O7!%6{`EQ6BQ6!%6pK!$?[\!%6Z,!u&b!$?7+A!%sI%[!$ASI!$7=F!#Y\&9bO3S=I!#Z?G=I!%ha5S=J!%9+UU!s+$PS=K!zN4`f4Q1^f3!%h{$=L!%9'%`!%91$f2f4!#NU$^Q1]f4f5O2f6O!%rm3|O2S=M!$M{$=M!%i+>!$>=BPS=N!%iA2qfsfpf1fZfhfi!$>C&!#\0%!%9b7=G!}a&Q=F!%9b5=G!#MJ&oO2S=O!sP4=A!s5&!$9]$!#6@$3S=PQ8P!#6N&!tD+=PQ=F!#M,2T!$a[P1Q6|!#Bx%{Q:2O4S=Q!#@N+!$^~2]fp!w9&!%9X$9A!#Bu0TO2S=S!#9L2!$b]&=T!#Ai/!#n2%O4S=UO4S=V!#C-A!#Dq%S=W!#C-5=!$Ut$S=!'3k&S=YO2Q9|!$]E-9yQ<N!$%R$=ZO4Q!#Dp'!t82!#C-/!wk%!#f^&!#>q&!sR&k!#ED,=!#{|$=\fvQ23fuQ25ft!#\H,=]!#C'+!&bD&!#<z==9!#<zM!#CUQ!#;T1!s8%!$6K'S=_!#:x4`!s95a!#CP&a!#CP$b!$>w/!#CP/`!#CP/!#RC-!t:$!#Ck,!s\+m!#g7$S=c!#R;0!vP=!w}%=D!#Hn,!vX4!#Rm4!#CS+S=dO2S=e!#@v3!#CV0bO2S=!%9o2=;O2Q=fO3dS=!%9o0=b!#CV+!%9o9!uY$!#CV$!%9o/!sa$=i!sa$!%9o<!|G;=WQ86!{h+!{W'!zd%fvQ=e!za4!%9?1<vQ<oO3Q=D!#Ca-DQ:iQ<uQ1[!#M3&O2S=kQ!#@l'=Y!w+%f0O2S=l!#@d'!#xL';wQ;wQ<{Q=kQ;xQ:F!#M|'!$d2'=R!$_j+=XO2Q1[!~A'O!$_d-!s;'Q!$cr4q!#4X%!$u#%=n!#8s%!$tb$!$_p,Q!sI&Q!$cb4r!sj&!$qj%=p!#:/$=p!$_|2Q!sI&!$c]2s!sg&!$lO$!$`00Q!s<'!$cX1t!sZ&!$f'$Q=rO!$cX,!s<&S=s!sW,u!sW&!$dr$Q1D!#rM4!#D17\Q64!%SOC<f1Q6:O!$^-Y!$YMQ:b!#@7%u!$YM52tO3Q6G!$YM6!$Y6@!sg$2tQ6IO3Q2wQ!#~?$=u!ss3!#@hJS=v!vs,!$WO-2!wO&w!$WR+1!$WR6Q1w!%S5%Q:iQ=w!sH/!#@24S=xf0f2fxf3f8O4!#?k,!$V:%!s+$^!s+$_!s+$`!s+$a!s+$!$Uu%O8Q=Cg02hiS=yQ<u!y91=KQ!#A34rftfqf1f[fifj!#A33!#er'|Q=D!$$W'=!#h`$!$$W&V!#?sO8TQ70!#?s%tQ9yO4Q!#?3'!#>31=o!#?f$G!#?f0!|$$z!t/7K!#@v&S={!#@y&!#@v/!$#?%!sv$!#?nA6!so&|!#?n6!~f&1!$%d'u!#?O-!#\R0f!&KW$9D!u<1UO2S=}!tK9!#@%/T!#@%0!#@z/3k!$CN&!s$%fxQ23fwQ25fv!#[}4!#DXE3!uo'Q:1!uL@Q=m!uM/!u@2=W!#a:'=~!#By/!t}-S>0!#:r9{Q86!x'5!vr/qO2O2S>1!%#M$>2!y\/!s+0!vk2R!vk1!#`o/3k!#F+,>3!vn$wQ=efvQ25fu!$'N6!#H^&U!{i8!uV>!yj6m!yj2!uv'!uS'!t`%S>4fwQ23!tc5!#EM&>5Q=\!#>96!#Dm3;!#DX02!s%K8mO1S>6!#DZ2!#Dd,>!$TU3S>!$TE&>!$TE$>9g02j\!#a,5>!$TD-1Q5JO1S>:!s@$6O1S>;Q3EQ>:Q>;!so%<O2S>=Q49Q=]!#CK/>9O2S>>!#CK2eO2Q>>O3dS>?!#CK/>!$Qq+>@!#CK8!t6$O4O2S>A!#CK-!sa$>A!sa$B!$Qq2>4fwf0!wx5!$Q6&!#|H$=eQ4xQ>:Q19Q><O3O3S>CQ23g02kHQ=dQ22!ul$!%JK&22O2O5S>DO4!$<&$lnS>E!zO+>5!v,&1tQ=]O2O5OD!#QZ,R!#Qy%f0!&<q%;ODi2c3sfE!s5$cOD!s-3i2d3sfA!s5$d!|_'iQ9!&1h$!sq1!sZ%!#8r+N!#8rC!$Ly1!|/0]fj!#<c$>!%f7$!$?U,X!#7p:9!#7_6>F!|s2!$700!%Kc0fj!sI$!$DL523!$LA4!}5+GQ1uQ;KfoQ;D!$Vr44eQ;=!vH/!vJ'!se$Tn0112J01!$VJ$f0!$4?%!$j,$J!sT,!s0+d!s+$M!st%!s2-M!sv$M!{C'u!$jY$!&K#%!&Ym+Q5z!%<z%!&YS'Q!&Kr,6V!s^0!&K_,6W!s^0faQ!&C>,6g!s]%!#[K&!s='!%>6$Q1^f1!&BE+S>HQ1^f0!&OH$!sO%j!%<j$>I!#B/%>I!#[t$3O!%,@+nT!%<bK>J!tY&>HpB!%<b,>KQ6oQ1^fcQ6nO2!#iK%4QQ99Q!':4$!%}q%!$pv$!$4J%!s4&!#4'$LO2S>MO!#xU5!sM+S>N!#gM&S>O!#xX54Qf0Q!sk$!sP,!$'C1Q1\!sH$O2Q>O!#ga%>NO!%yH,9Z!sG&S>PQ4w!sW+!#CI&>P!t+$!#\r&4QQ8y!tC,eQ99Q!#y&&7v!uw$!$3I&>L!#4;$QQ8>!s?$?!s9%!t$+QQ>N!#]82!&+7$GfiQ5^!&+7]T!#96+R!#9I4S!#9I&!&s'$>TQ7u!$&D8!sd$!#sl6j!s<$>LO4S>U!&'2P>NO2S>V!&'#6F!&'#:;Q3oO1S>W!u=+2S>X!&&w@>TO2S>Y!#:e15^O2Q>Y!&s>2>T!&s>@>!&s>'>Z!#:_/TO1Q>ZO3d!#W%;!&&/$7aO4fjQ>X!&%v5!zy$S!y#%!#s//g02o4Q>NQ4uQ11!+>c$>[Q3BQ>[!xw&5PO1S>\O1S>]Q3EQ>[Q>]!xE%^O2S>_O2S>`Q!|u5dO2S>!$[T+!|&&!&uk%!|Q'g030!%S+&!|F$>_!|[%a!{y,>`!s5&8:g031<S>bQ>Ng031h!tu$9Q>^!{p%cg032SQ>NQ>^!|q/cQ>a!%x[4!%tGF>V!%tG1!w1?!|OO!s>=>!%t7,S>d!|l5!#v:3S>f!}#'f!w`%gg034=Q>b!}%7e!#aE;!t<$!}-$^O4S>h!}-<!&1h6!xJ$S>i!vO=!}-3;Q!|~1j!%j#@>gO2S>k!|~2>XO2Q>k!|~4g!|~Bh!|~+l!|~0gO1Q>l!|~?!s+/!%sr186!%sr1!#A:2!%jK$7\O4S>m!%}728!#Sm/f!ue$nO2!%|s'8X!#K0$oO4fkQ>j!%t:<!{X$!#~Q0<XQ7_!wj&pQ!}e5]fg!}j$O2S>q!#;^+r!$?T2f!}d'!sp$s!sW%tQ!sO7!su'uQ>r!~^'uO2Q>tQ<]Q1dff!$?x67_O2Q!t#'vQ4wff!s5%!~,+vQ>u!~}-p!s5&!#;h$!u[%3S>wQ<`!ui'!sb,wQ>u!~i3J!#XwO3Q!%jS&!%KE'>x!%dc/!#GJ1f!#GJ%yO2!x;&O4Q9HQ>m!#GJ;I!#GJ6y!#GJ1!%d8071Q!&G_%!$m0/!s+/!$XJ1XO2S>z!$4r&>{Q5H!&V`$!&VS+k!&S['>|!#Us$flQ23fkQ25fj!#H46!#Y06!|32>i!|36!{;;!#pjB;!#6L3!s%$!%0L5>~!s94?0!#66%?0O2O3S?1!$CU;!sd$2O3Q:v!$C=$?2!#5t;!&2E7>q!&23+!un2S?3fk!#?|6!ub'2!&Ta&?!$7L'S?5O2S?6!~b4!#61/?1O2S?7!#612jO2Q?7!#612?1!#61@!uh$O4O2S?8!#61-!s^$?8!#61J!|;286!{yK!$_s%!vz1U!{Y:>!#Zj/fh!|@%!{D&!{3%S?9!{6$?6!{65!$D\0>nQ>aO3Q>q!%0T3JQ>}Q!x-$!wR4!zy:2!s57!s;+!#>Y65JO1S?:!zw/;!{23!s$3S?<!{B'<!{B%=Q5Og034i!{D&!$r+-!sv$!#>R8!tF$2!%0?'!#[+$!s/$!s}%>O4S??!{r&!v#$!%'='!',P$8VQ>qO3O1S?@Q!'<p7!{</AO2S?B!$zI1?C!{MB=O2S?D!{M2?6O2Q?D!{M4=!{MB?!{M+E!{M0=O1Q?E!su$b!{JQ!#8_1h!#;`&?F!#8_7!zV%f0!zU;!%/@&?@!#]9%?6!%/0+?>!%/0,?6!'<x6?CQ5cQ?@Q?5Q5[Q?A!%/,%?>Q!'<h'?A!'<h$Q5eQ?@!vY$!&$~,!xH%>zQ?F!&$~7!sF%9!+\R,j!uj+G!&$v4NQ!#Z<$!~U6?!#[L:Q!%/+$dO2S?HO2S?I!#[Z/!&#>0;X!%{63MQ!%,o%Q70Q9!'A;&oQ!'60,!zF3!#[|5i2e2K!+JA$e!%y+-!'?Z-9>!#Uf,fi!v#&!{x%J!%w8-!$>Z%TO2S?K!#Zq+8wQ!'6>,?IO2S?LO2O1S?M!'6@09RQ5{!s+$|Q9R!#sl06NQ!'%S4kfmf1fTfafc!'%S5?NO!%t4,5xQ9R!tS'G!u9$1S?O!u7/?L!u+2Q9e!%zI$S?P!ty1?HQ5{!s+$|Q?H!$A39!'$|-!'$UD!'#>C!&~Pf!$@PF_O!$=?F6_!&~zk6bQ6cQ!&~K,Q1]f3!|'&Q!$&Y$?Q!&~T]mf1f`fa!&~T5?R!y:3KQ?H!xa%S!%zK4!y%$Q!$c;$!~n&TO1S?U!%zC-5xQ9gQ!${Q$!sK&!#cv$!#}]+2}Q?T!#bk$?W!t,,?VO1S?X!%z;,Q9jQ?T!%z6%?WQ>JQ>Kf0Q9pQ!%un$!vB$Yf1O3S?ZQ1^Q?YQ9p!&~51RO1!&zb$!$wP%R!&}i2`!$wQ%!&{c3!#]v$!$tK0!st$!&{P/SQ!$UP'!#4S/!$^a0!#5T1p!#3P&2!$^x1S?!&IY,<x!%rP2:8!$<7&Q9CQ:9!#5Q%tQ5\!$Vf27LQ!&q?1!t%5::O4S?\O4S?]ftQ7R!$SX3S?^Q7UQ7VQ7X!$p%1rQ!&nr$!&nf]!$\{@q!vC,!$\u%<wQ<x!#8k-=U!$[:2=0Q!#za%Q9{Q=1!v@%O5fuQ7bft!$p-$?_fs!$p-3?^O2S?`!$p-%r!&n,2kQ7fQ7k!$mu$?`!$mu0S!&l-,Q7nQ?_!$mu1S!&kw3!&kk0!y\$!wK9Q7tQ!&i&=!z#27{!$eb5?\!y;$7~!$Y$481Q82Q84!#IvG!wv286!$CZ$?a!wb==2O4S?bO4fuQ7~!$Wp<!&f<$!&d~/Q!&dy$:7O2S?cQ1!$Wq51|Q:K!#3m$d!#lU/!%wt$!$;`&8DQ!sF+!&db6:6!sj%e!$U<'!tC%fQ5{Q:6Q5|Q:6!#=&Eqfsf1fZfgfi!&^_I?!'B-$?e!$K{58M!sE7?c!s5&!&Q'':7O3S?gQ!&^J$:7!t9-?gQ?e!$Kp4=^!xKE7{!}+2S?h!yb$!x::Q8_Q!&WU1!sW%!}T0T!#5l5?d!#5]/!$Da$S?ifuQ8!$DB58gQ8hQ!&UgI!$Mk17{!$MQ&=SQ=UO4S?j!tr4~Q:5Q!{:'!$C='8!$C=C7zQ<~O3Q?d!#Py3!w9$!uH9Q8rQ!&R5'!sI$!%RZ1?d!%W@&?k!&@b7?l!vC594Q95Q!&O0:!uk;!xk+!#70-!|1&O!|1%m!#74/!v<'f0!v;;L!uE6!%Ty%9:Q!&N\3?lQ5cQ?k!&N\59<Q!&NF+?k!#LF2!t+&m!&NFL!$7m%!&N<6X!#b5O9AQ9H!$<-%xQ<zO4S?nQ!$;V'!$:N1=!$9s$:!{M$!s@%!tA$O2S?o!t27K!$=4&S?p!$=7&S?q!$=:/!$UA%O4S?rO!$<7B8S!su&s!#c22=s!$5C,0!$9;-!$5w0ft!#=,$|!u:1WO2S?!&2=E1]!&+&%S?uO2S?v!$8O-!$;$/3k!$y&&O4S?w!z+$zQ23fyQ25fx!z,-!#cM&?x!wwFI!uz'Q:5!u_57{!uP'!uC2=|!$<r7!tp+O4S?!$S,3!wp2!|i6!&Xs$?z!$B7+!$B&:!sc/!s]%!vV+!$=203k!$B7+S?{!s,%|fyQ9WfxQ25fw!#Ri-pB!&LiD!$=>%!#49&}!#Il$!&L?<Q!&L:7!x^%~!ug$@0!&L:O!v>$!&L:4@0Q9`f0Q?~Q5{Q?~Q!&Kj$?uQ!&H~-?u!#Ma%u!&H~'?u!#=hEwfyf1f`fmfo!&H~3@1!&H~7?~!&H~G!&4,$S@2!uL&S@3O!&H~;!&4D%@4!sS+5!#Ml4@3!#Ml$@!t^-@5O1!#Mi1@!#5D$4Q@6Q9nQ!&Fc0!&4u%@7O2S@8!&Fc3!s9$!#7c$!&F^,]!#6+PuQ:1!zu%?tQ?sO4S@9!#3J+[O2S@!{_49J!#4a$@;!#3O2y!#qY$@<O2S@=O2Q=W!#4C0]O2S@>!|^99C!s}&?Q=}Q=|O4S@@!sa,YO2S@A!s[4!#8:$S@B!#3D&O4S@CO4S@D!#6xA9{!sa&E!#6x21xQ@<!#s+1?p!u>/ZO2S@F!sx4@!sx&!%BC0yO2S@HO2!#:+$@I!so/!yV$!&]lH!&9[$S@K!#3q/={O4Q!#:J+k!#:3&O4S@LO4O4p+01@Q23f~Q25f}!#7L5@M!y?E:2!vN'Q=z!v'$S@NQ!uy+@GQ7{!uV$O4Q!uF2@;Q=S!tv$S@O!ty,?s!ty/PO4S@!%{O3@@Q!xa+@B!#7U51]!&=9%S@R!#;q,O4Q@:!vsE@!$L]0=W!#9\/k!#9V&O4S@SO4O4f~Q8}f}Q25f|!#7Y-!&FR-@RQ:DO2Q:EQ:FQ@!$`$&!$`b&@K!&En/@!%e1&!sa$!s3'O!$`j,!s;&!$`j5!&?N$S@!&B}$S@U!#6T$@!&Bu$!$`j-!sI&!$`j5!%W=$S@!&B8$S@!&Ah%@!&Ah3Q!sI&!$`j1!ys%!sb%!$n3$!$`m1!s<'!$`m0p+01A!s]&!+|t$Q@Y!#6@+xQ!s<'!sW/!&h0,Q1DQ:Fp+01!,Dh$!v~+p!+#T$!w$,!s7&!w&'!s5/!w+-!s=,!w-2p+01E!tw&Z!v~&Z!sf&!v~+!sK,!w$2p+01!$Gx$S@[!vx&[!vx3!sK,!vz/p!']G$!vo4!s>-!vq-p!'Zd$VO2!s0$!vh-!s@,!sP,I!vb,dQ!&7U-K!&7U+!vz$!$^-/W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!$_rMQ8BQ:j!}9$Q:kQ@RQ8aQ!&4l]?}!$Gc$:oQ!&31-XQ?xQ!#BK$1!#BK1Q:uQ!&0Y1!#D_C:y!#DD,!#CQ%@\fyQ:|!#CQ3Q:~Q;0Q!&-`I!#Kk17{!#K[&?oQ?rO4S@!+i99?s!#;@&S@^!#Ga/!$o_%!#=r%!#H~&:|!#H~4!&-`@!vb$!u\9Q;9Q!&'Q'!sI$;E!v#5;GQ;HQ!&$B:!uO5!u>2:y!u>4S@_fzf0!u@;LQ!&#L$!%~t&!%~_=Z!#AfPG!#A4&!#:r+`!#:r/!#=K1v!#AH%aO2O2!#;4%Q!#>x1@B!#Qa'@b!xt0!$ez%O4S@c!#PX:@!&w56@a!#6'+!tH$!#:z0?!+3O/fv!tk%u!tk%A!ut7!#<#14!#<#/!#Ns03k!$cc&O4S@d!z5$|Q23f{Q25fz!#?g6e!w@FD!#B=&Q<w!uE$S@f!uH07{!u94!y_2!te-gO4S@!#^Q3!wE2:y!};-!v3E2O2S@i!#SE-!$l+/3k!#Up,@j!s,%kf{Q;]fzQ25fy!#Om0!$RE,;^Q?v!%~;$@l!t@$Z!%~;1@!%H+%@mO2S@n!#eV1?u!#eV+;bQ!sF+!%~%3?!$zk'@o!#eV'?vO2S@pQ5{Q?uQ@1!#dm3:iQ@!&b?$O2Q@oO!%~%4@p!%Mt&!sE/@l!s5&!%M_$!uY%3S@qQ;g!ug'!t9+@qQ@o!#dm2ZQ@eQ!vc%D!vc2Q;lQ!%{;1!x_D!x=%@n!#[Y+?oQ!wq%f{Q;o!wn4Q;qQ;rQ!%yPI!#3117{!~o-!~?@!{X+r!{X086!{X-!|x+;o!|x5!%yP0@i!%yP$@n!#8:&!%#}0fxQ@mQ!%y/2;zQ;|f0fz!%w>?xO2S@s!yy$!$ue%@H!sD$!#6o&\!#6oC!#Jw1!#6P1x!#6P%tO2S@u!#Ml%!#K<$!#Jd$v!ve:?!#5~6t!#5~2|!#3F/!#K:&@s!#Jx%S@w!#J{$!#J0'23!#J04!#5/'!#^>F|!#RX&!#RU&!tN07{!#L@3!xt2!#Kl'O4S@!#@O3!#N1186!#9{9!s+&!#5%17!#86/<z!#^M/k!#:>-!wK$f}Q;of|Q25f{!#4{5!#~I-[!%w>7y!%f|$@{!%w>&@|!#~l+[fyQ1jQ@{!#~k%h!%w>6<8Q<9f0f{!%tZ?[!$#55[!%tZ'!tC$!%tZ0\Q@!#`]&!w&D!#<I-zO2S@}O2S@~!~K/!vL<Q<?Q!%r/1!t>PwO2SA0!#?Q/!t;+<E!wa4SA1Q<HQ<IQ!%p<3{!$:Z%@}Q<LO3SA2!$#G%A0Q1!%p-J!#U%Nf{O2O2SA3!{W-!|t%O5f~Q<O!|v$O5SA4f|!#~p3A1O2SA5!#~p%{!#^~$!yc$A!,||,A0O1SA7!%ox0A0QA2fPQ!%ox3A!{e%7gQA2QA6Q1]QA6!%ox3A!$h4,!#;w$@}!%ox2A6O2SA8Q4yQ@}!%ox-z!%ox&A9Q<V!s5$!%os%!%oh-A5!$$q0\!$$q$A2Q!$$q$A4!$$q1\!u$$8Q41QA9!%oh1Q<XQA0!%oc$A!-,^$!#?4%@u!#>v&SA;!$VF2w!%n]&A<Q!sD7!%oc%A=QA!&HU$:QA=O2QA<Q!%o^$w!$Vd6!zj$!t#'>Q4w!t6'!#>5&A>QA=!#>q+A:!s5&!$J0$!u>%3SA?Q<`!uL'!sb,?QA=!#>q2]Q@M!z\B!#82-SA@O4f~Q<E!#851Q<eQ!%mJ1!#9q$!sW'g!#8f3Q<iQ<jQ!%k_I@9!#8A,;Q86!#d|&@>Q@C!#>l;E!#`/'AA!~]$I!#;c%LO4SAB!#aG&<g!#aG4!$N+0@s!%kb$@u!#>d&<rQ!%i6-^!#MQPyQ9t!#h9%oQ@BO!#a_,!#=22]fz!#=|$ACO2SADO2Q={!ur$!sM$!tK$O2SAE!sf&!u`%!sr&G!#Md&O4O4SAFQ!#g,@!#iv%SA!#M^6AC!#>^+SAHO2SAIO2Q?s!#<~/;Q@~!#C#$AJ!wf%!t88!#<H/!%3}0!#>503k!#iC,AKO!#fD%AQ23!x'%25f~!#?U4!t]'D!zD$!xX=Q=7Q!%fl1!#jK:@EQ=9!#ir$!ya2!t+'=;!y^4Q==Q=>Q!%dl=!w[;AGQ86!v|+!vk'!ux/=;!ux8!%dr@@=!%V&$A!wG%Z!$4#1ACQ=BO2SAMO2SA!$yY0DQ@<!#MR+=EQ!sF+!$4&3@<!%b@&AO!#MR'@=O2SAPQ5{Q@<Q5|Q@<!%b@@!%E84]Q=H!'qaI:f5Q:_!%b;y7!%b;f!'pa$:cO!%b;H!$I]E!'ry4!%_K$!%_MYV!s+$PSAQ!wa7`f5Q=L!#fI$8KQ!%F,$!#h'%^Q1\!%_D&6eQ1^f3f5!sA+]f5f6O2!-;U$!$J=,5!#5?%R!#h+$AR!%_eD!&w&C!%_q%AS!'F0$}!#|2,|f~f{f1f>fqfsftO;!#GK/!$:x7AP!%_u&AO!$:x5APQ!%_j%!sE/AL!s5&!$6M$!}8%3SATQ8P!}F'!#=>+TQAO!#=>2_!#9TO:0Q:5!#6M$@AQ@G!#7,-!#x/2]f{!w;&U!#OZ'!#9Q-_O2SAV!#4G2!#{f%!#8E/!#TF%!#7N$W!#9_A!#;D%SAX!#9_6!#ql$SA!,mk&SAZO2!#;m4A3!#bT$A[O4Q!#;F'!t82!#9_/V!#9_/!#7q&!sR&k!#;r+SA\!s,%!#p{%!#9b$AQ25!#6p%!#JR+^!#9h1!#7u==9!#7uSQ=bQ!%]F1!t/>!ub%AN!#=+,!t78e!#9-6Q=gQ=hQ!%[^=!xD;AXQ86!we+!wT'!va%!v^%!t@%!v^6!$?P1AD!%[g$AN!%[g3ACQ1[!#?j&O2SA!'UA&1:QAZQ!%[]<AHQA_!%[]%A!#uy1!z%$!#uw&AYO2!t2$!#y'&!#yq-!s;&!#yq5|!|N&!,Fe$SA!+$O%A!#hD$!#yq-!sI&!#yq5}!sj&!+pr%Ac!#6#$Ac!#yq3!sI&!%[]2~!sg&!&a[$!#yn1!s<'!#yn4@!s]&!&ct$QAe!#yn-!s<'1!#zG0|O!#yn+!%UJ0vQ!%VW$p+01D!%VZaAMQ=yQAC!t11AQQ!#7o&~!#7o,}!uB$f|f1f?frftfu!#7r3!#6]'IQAN!#_u'A!#7e$!#_u&a!#6eO=WQ<w!#6e%:Q@?O4Q!#6$'!#5-1AbO2!}K&!#6[-aO2!t+7K!#7e&SAf!#7h7!#^Z%!ss$!#6fAx!to%!#6c5!y_&!{Q&2Q@;!#6D-!#Ix0f}!u6%!'jO1`O2SAg!tH9!#6v/Y!#6v/!#7o03k!#sE&!s$%!yT$!#6p%C!#38%B!#IW5!wfD<z!uu+@F!uU@QA`!uV/!uI2AX!#Nc7!u'-SAh!#5p9fQ86!#<p?f|!#<e'SAi!yY/!s+0!vn2X!#:f0!#<y/3k!#<y+SAj!vq'C!#7'%B!vq&A!#br6!#?V&`!{o8!u\>!yv6`!yv3!u|&!u\'!ti%SAk!xW&3!tl;!#gg&AlQ!#<~&!#9F9Q>9!%S<$QA^Q>?Q>@Q!%S$4!t?&f0!t>;!#{}&>CQ23Q!%RR%Q!%RM'`QAlQA^Q!%RM$A^!%RM2AU!%RM5!s-$c!s-:!%R?,@!+sW$!%R?@Y!#mLDf!#z~:Q=!$LP%!#p:+g!#Y5;B!xF6=!#m<2!#j#0!$Oz0fu!sI$!#sF523!#x64!~8-@_fzQ;D!$$b4!%R2xe!st%!s2-!s++012eQ!$/}%J!%QX-!$ue-?M!%R809RQ!$tW,?O!s^0!$t?,?P!s^1?HQ!$n{,?S!s^&!$H8&?U!%R3%!s4%V!$G#-!s:&T!s:$SAm!s7'X!$Gv,g035[!$n9+AmQ6lQ6mQ?ZQ6PQ9pQ?YO2!$G$/RQ!'`9:!&l_@o!$iY+!&lY0!z$,9}Q!'^p1:A!&F4&Q9JQ:B!#6[$fsQ?B!'^;5!#>X/g036=!'c<%!#Q4%q!s0'!s;-Q1[!'[e&An!#Pf0Q:F!'\|%!'Yn+s!$;D-!s_&O2QAn!#DJ/!s?&!'Yg2!'\/%Ao!#D>%!%l6$!#D>,!sH&!'Yg2!'\-%A!%xi%A!%xi3!sH&!'Yg/!'gh&!'Yg/v!sN3[!$WD%fw!sM+5eg036n!$W]&AqeQAq!+Lg866!#YnG!+}S+:O4f3Q!,2b-!&:-]:b!'R?$ArQ6KQ8H!#Y'f8GQ6BQAr!srIg038W!u5_!,0`%!#ZC,!#[dE!'xf&!&>{E!,2X,@!+MkZ!xi06PQ;{!#Zw%!+p{$1^f3Q8JO2Q!-le'2f3O2f4O!&;`'!sR$f!~[%1^Q1bf4O2f7!#ZQ1!#Z]BPf0Q:efxfwfyf9fDfjfm!$WP&Q:e!#7F$!$A`-!#Jl5i2f6__sat!$A9$!-93$;!$AG%!#8BA!#9@9!sJ%!#9@/!s-1!s+$!%dR;!s|:M!s|+!#Kx%i2g4HDR!st%g!st'012gi2h4HDR!-UI$h!%bu$n201100001012!s/$00i2i4HDR!#Mh$i!sh-ii2j4HDRa!s4$j!sh?k4HDR!'Rr$k!uH-k!-JH%o!#?n11v!-H90!#>v/!-_^$|O2SA!#6-%!#5e$fg!-60+AsO2Q2B!-HR+!#9G+O!sU'!-`Z%~!-iy4OOfRQ23fQQ25fP!#?>81v!-Qu<!-oF0Q1]fN!tC'!-`Z%~!tA3fROOfQQ2:fPQ25fO!#@7/i2l3_H!%gD$li2m2_H!s2$m!w9+0!w93!sF$;i2n3AZ!s3%n!sSEo3AL!}t%o!sS?!ym%p2R!-\5$pi2q4RIMG!s4$qi2r2DJ!s2$ri2s3SB!t{%si2t3SB!t;%ti2u2MS!s2$ui2v2ND!s2$vi2w2HI!s2$wi2x2!t^&xi2y2A!%j8$yi2z3HDR!s3$zi2{3I6!#K>${i2|3I3!#HE$|i2}3idx!s3$}i2~6needed!s6$~i302m!{a$30i312SB!s2$1i321!{6$!sl&4i332fc!s8$3i341F!s1$4i352t6!s2$5i362t5!s2$6i372t!t\$37i382t!yI$38i393s11!s3$9i3:3s1!v$$3:i3;2s9!s2$;i3<2s8!s2$<i3=2s7!s2$=i3>2s!t0%>i3?2s!t0%?i3@2s!t0%@i3A2a!sV%Ai3B2a!tl%Bi3C2a!sb%Ci3D2a!sb%Di3E2a!sb%Ei3F2a!ug$3Fi3G2a!tw%Gi3H2a!tv%Hi3I2!-az$3Ii3J2s!s>%Ji3K2t!sb%Ki3L2t!sJ%Li3M2t!sJ%Mi3N2tp!s2$Ni3O2g!s2%Oi3P2s!s2%Pi3Q2r!wA%Qi3R3RN!yg$3Ro").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition wpiece_ok (iv : Z * Z) : Prop := AIMG_HI <= fst iv \/ (0x1aa4c8 <= fst iv /\ snd iv <= 0x5fa510).

Lemma disjoint_img2 : forall W A n, Forall wpiece_ok W -> 0 <= n ->
  (A + n <= 0x1aa4c8 \/ (0x5fa510 <= A /\ A + n <= AIMG_HI)) -> disjoint_from W A n.
Proof.
  intros W A n HW Hn HA. unfold wpiece_ok, AIMG_HI in *. induction HW as [|[lo hi] W H1 H2 IH]; cbn in *; [exact I|]. split; [lia| exact IH].
Qed.

Lemma poison_cells_frame2 : forall m m' W,
  poison_cells m -> munch W m m' -> wmono asegs m m' -> Forall wpiece_ok W -> poison_cells m'.
Proof.
  intros m m' W PC MU WM HW. unfold poison_cells in *. destruct PC as (P1 & P2 & P3 & P4 & P5 & P6 & P7).
  repeat lazymatch goal with |- _ /\ _ => split end;
    (eapply rw_cells_transport; [eassumption | exact MU | exact WM | apply disjoint_img2; [exact HW| cbn; lia| cbn; unfold AIMG_HI; lia]]).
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
             F (Z_to_bv 64 0x3d67c) fc None m' (seg_rom asegs)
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
  rw_cells asegs m 0xd5e4d [C1 (Z_to_bv 8 1)] (* [comment removed for export] *) ->
  rw_cells asegs m 0xd4fb8 [C8 (Z_to_bv 64 SB)] -> rw_cells asegs m 0xd4fd8 [C8 (Z_to_bv 64 4096)] ->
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
                  t3' t4' t5' t6') F (Z_to_bv 64 0x3d67c) fc None m' (seg_rom asegs)) ->
     0 < id < 2^31 ->
     implS asegs RNG' (aembed ATOP k) (epostF Q)
        (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0' t1' t2'
                  (Z_to_bv 64 (ms - 4096)) (Z_to_bv 64 n) a0' a1' a2' a3' a4' a5' a6' a7'
                  (Z_to_bv 64 AB) (Z_to_bv 64 size) (Z_to_bv 64 UB) (Z_to_bv 64 (a + 6128)) s6'
                  (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 (UB + n + 7)) (Z_to_bv 64 t) (Z_to_bv 64 1)
                  t3' t4' t5' t6') F (Z_to_bv 64 0x3d67c) fc None m' (seg_rom asegs))) ->
  implS asegs RNG (aembed ATOP (poison0 UB (Z.land n (Z.lnot 7)) k)) (epostF Q)
    (MS (mkR (Z_to_bv 64 0x3d3d0) (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0 t1 t2
              (Z_to_bv 64 0) (Z_to_bv 64 n) (Z_to_bv 64 AB) a1 a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 8) (Z_to_bv 64 size) (Z_to_bv 64 (rz_size n)) (Z_to_bv 64 n)
              (Z_to_bv 64 AINSTANCE) (Z_to_bv 64 S) (Z_to_bv 64 (-8)) (Z_to_bv 64 7) (Z_to_bv 64 t) (Z_to_bv 64 1)
              t3 t4 t5 t6)
        F (Z_to_bv 64 0x3d3d0) fc None m (seg_rom asegs)).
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
  all: replace (ret_pc (Z_to_bv 64 0x3d5e8)) with (Z_to_bv 64 0x3d5e8 : word) by (symmetry; apply ret_pc_even; [clear; lia|reflexivity]).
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
       | |- rw_cells _ _ 0xcfe08 _ => assumption
       | |- rw_cells _ _ 0xd85f8 _ => assumption
       | |- rw_cells _ _ 0xd92e0 _ => assumption
       | |- rw_cells _ _ 0xd7e5c _ => assumption
       | |- rw_cells _ _ 0xd5e4d _ => assumption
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
