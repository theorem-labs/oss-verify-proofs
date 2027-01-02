(* reloc-zl14c 9933d8061f19fff6fe7683df5432ab2c *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Stdio Driver.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import F_memset F_memcpy Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import F_printf_iface F_printf_core F_vfprintf.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_pieces Printf_fmts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import F_vfprintf_stdout.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import Printf_bridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg Stdio_kit2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fprintf () := KReplay.lz_vm "#$eLI99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4Spec6Driver8diag_msg00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z00C:!wKtUnpW5Plain>F_printf_ifaceCfwritex_stderr_stmt!tN~!tN4Fstdio_!tS$_flush!tQ~!tQ9<!uq&wfile!x&25Logic2eq00C!zp@7Z_to_bv!zs>Z02!uM~!uM49!|{$args!u0A;bv_unsignedC!~]t3Lib5Frame3stk!uv~in4PImg5psegsC56Stdlib6ZArith6BinInt1Z2le!sB<3sub!wg~!wg4=FPRINTF_DEPTH!tH~in:StdioFiles;GLOBALS_TOP!vE>t!vE=pow!t{~!t{09ssp_cells!zXy3Mem7mem_inv!t0y2FP4frm!#3DAD!}:-_in_rang!#4983and!#;a?Z01!t:A:bv_modulus!#:G;4list00C!#>Lx5Monad5implM!tQ=prod!#;p-!sF3uni!tqx6Common=P!}a%pieces5outsk!~|~!~|4:OUT!#='%!tE~i!u^+bridge<FLUSH!tF&K!wbA1K!yUA1I!#B79?!s<2>Riscv!sE+=machine_state!#AE~ain9F_f!w=%Dv!s/&!#AA&postC!uY;3sn!#;ty6MState2MS!#<|~3mkRK!#E~B2!|l|8PropExec7seg_rom!ubzITree?impl_epost_monoI!t:yNodes4node!#4Ev!t1,7at_node!#7D~d5mbi!{Hw!t1%Stdio=!|v'ieces!t9~io;!#K+,!#7k~!#7k2A!#3Y&diag_postK!#:n@1!#3w<fst!#8W~!#8W1!wc'!s4%!}T~e9!}T$!}N$:!t4}3Exc3exc!}Q|!t4$5epost!#C?74Tru!#:k~!#=b5!vw$tforall!tF~!tF3Boutsk!#T{%leavesK!xH~!xH+!#?v2!w>/1!tP~!tP,2!#@9~!#@9,?vf_to!#3[+!#6:~o>!~h&!tJ&!uY~!uY/!#68'gen_proo!tG~!tG0@!tG/stm!v{{!#dA%6s!x5$K!t3~!#eN-1!yA~io<!#=a$_usa!#9&v!#Dj%;!#3t%fmts;A_FMT!t?%!#`I9x!#8Az3Mem8bytes_a!#JG=app!v%|<F_fmt_fp_lib2zb!#NPA2!vA,5Lists7ListDef6Forall00!#[<;6modulo!#[\<opp!sC=ad!#Dyz6Prelim7zlength!w0|5FmtFp7INT_MAX!z%9or!z%~m>!z%'_bound!wp=of_n!zO>6!vH&!#6M~D!#G,'core_c!va$9zb_!tJ%!#Zs;3nat00C!v|76eq_ind!sB23Nat!yt$4!v+&!{>%4List:!t;%_!}7~!#4:/9!#48+!~N|!t=&model4parg00K!t;~!t;31!#fw~!#fw%_kit2<fmt_!{W'!#C^72eq!#vh=4bool!#dV-!sF81!#J&zmage:ro!u8&b!z\+9micromega;ZifyClasses7rew_iff!sMB5mkrel!|'87iff_sym!~s34Znat5Nat2Z7inj_iffK!}2@2!tRB9and_morph!sOB!}e$ff!t|88iff_refl!sjCmkapp!taC3inj!sI68ZifyInst7Inj_Z_Z!v|Ea!#:a,5!v^$8PeanoNa!#3n+!w#B!sIA8inj_succ!sJ>9is_nonnegI!u#5:ZM!u2,!s`$!zs$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01K!t8L!sQ77EnvRing5PExpr!stF3Op203!u&<8B!t<&C!wS@CZ!sT$Checker_sound!sXA=!sX0C!wg<4find!#5=;:comparison!#5C=!sL/2!sLH3!#@o75False!#=699!sC$_ind!#Ng~!#Ng,>!#X#$!#v&$!#6b,!#>@,7!sI%b!#AB;4andb!#F5<le!sC?tb!#:773and!#W292ex!zQ8!}C,2!}CF8!sJF5!|&E!t9G3!|NI5!vD<>pow_po!#5%&!sN<:pow!sJ'!tA59SatDivModCZ_mod!sP&!s{C7div_mod!zn83no!$$r=mul!sC=div!sC<=mod!ug$!#Hs@!sM$neg!sM25!ue$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!#@aw9LiaTuning9zify_done!{/@3!ytF6!zcE!sm7!#;K:2!zkD5Psatz!tF8!sO82!#Ac@1!tkN!#:KE4!sIE7!#n{~!#n{27args_ok!#MS{!$&A0Cp!s4/!#\2z3Lib4Step8rw!$2x%!#LA~:F_syscalls7got_ssp!#ytyCells4cell!#Oyv!t131!vT~!vT09ssp_guar!#7l85proj1!sA=2!#e/~!#e/-2!#e/~oB!{{&cannot_open!#Wy~!#Wy'A!#e5$!tE~!tE8?!tC~!tC0!#400I!#400!tO-!y\~!y\03!y\~ioA!uO&read_error!x<~!x<,@!y[%!tD~!tD7>!tB~!tB/!yY1H!yY1!tN,!yX~!yX04!t7~!t705!zi~io>!v_&too_big!yH~!yH,=!zf%!tA~!tA4;!t?-!#fF~!#fF23!{u~!{u/E!{u1!u`|!za96!t7~!t707!$8b~!$8b@stmt".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

(* [comment removed for export] *)
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac lia ::= lia3.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac fix_ret := lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.
Ltac ienter := lazymatch goal with |- Monad.implM _ _ _ _ _ => unfold Monad.implM; apply impl_from_evt | |- ITree.impl _ _ _ _ _ => apply impl_from_evt | _ => idtac end.
Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
               lazymatch goal with |- ITree.impl _ _ (?c ?s) (epost (fun p => ?Q (fst p) (snd p))) ?ms => change (Monad.implM psegs c s Q ms) | _ => idtac end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section StderrSinkProofs.
  Context {St : Type}.
  Variable B : Z.
  Let SINK := SINK_stderr (St:=St) B.

  Lemma stderr_sink_frame : sink_frame_stmt RSTDERR B 80 SINK.
  Proof using .
    unfold sink_frame_stmt. intros W m m' [buf st] (flags & mode & tail & rest & FC & FL32 & FL8 & BUF & LEN & BHI & BLO) MU WM D1 D2.
    exists flags, mode, tail, rest.
    split; [|split; [exact FL32 | split; [exact FL8 | split; [| split; [exact LEN | split; [exact BHI | exact BLO]]]]]].
    - eapply rw_cells_transport; [exact FC | exact MU | exact WM |].
      eapply Forall_disjoint_from; [exact D1 | lia | cbn [cells_size file_cells csize Nat.add]; lia | cbn [cells_size file_cells csize Nat.add]; lia].
    - eapply rw_cells_transport; [exact BUF | exact MU | exact WM |].
      eapply Forall_disjoint_from; [exact D2 | lia | cbn [cells_size csize Nat.add]; lia | cbn [cells_size csize Nat.add]; lia].
  Qed.

  Lemma stderr_sink_flags : sink_flags_stmt RSTDERR SINK.
  Proof using B.
    unfold sink_flags_stmt. intros m [buf st] (flags & mode & tail & rest & FC & FL32 & _).
    exists (Z_to_bv 8 (bv_unsigned flags)). split; [eapply file_cells_flags_byte; exact FC|].
    rewrite Z_to_bv_unsigned. change (bv_wrap 8 (bv_unsigned flags)) with ((bv_unsigned flags) mod 2^8).
    rewrite <- land_mod_low by lia. exact FL32.
  Qed.
End StderrSinkProofs.

(* [comment removed for export] *)
Lemma flags40_8 : forall f, Z.land f 40 = 0 -> Z.land f 8 = 0.
Proof. intros f. apply land_sub_mask. reflexivity. Qed.
Lemma flags40_32 : forall f, Z.land f 40 = 0 -> Z.land f 32 = 0.
Proof. intros f. apply land_sub_mask. reflexivity. Qed.
Lemma sflags_noerr_8 : forall (flags : word), Z.land (bv_unsigned flags) 40 = 0 ->
  Z.land (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583) 8 = 0.
Proof.
  intros flags H. rewrite <- Z.land_assoc. change (Z.land 18446744073709551583 8) with 8.
  rewrite land_low7, sx32_mod128, <- land_low7 by lia. apply flags40_8. exact H.
Qed.
Lemma sflags_noerr_32 : forall (flags : word),
  Z.land (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583) 32 = 0.
Proof.
  intros flags. rewrite <- Z.land_assoc. change (Z.land 18446744073709551583 32) with 0. apply Z.land_0_r.
Qed.
Lemma sflags_olderr0 : forall (flags : word), Z.land (bv_unsigned flags) 40 = 0 -> Z.land (bv_unsigned (sx32 flags)) 32 = 0.
Proof. intros flags H. rewrite land_low7, sx32_mod128, <- land_low7 by lia. apply flags40_32. exact H. Qed.
Lemma sflags_final_40 : forall (flags2 : word), Z.land (bv_unsigned flags2) 32 = 0 -> Z.land (bv_unsigned flags2) 8 = 0 ->
  Z.land (Z.lor (bv_unsigned (sx32 flags2)) 0) 40 = 0.
Proof.
  intros flags2 H32 H8. rewrite Z.lor_0_r. rewrite land_low7, sx32_mod128, <- land_low7 by lia.
  replace 40 with (Z.lor 32 8) by reflexivity. rewrite Z.land_lor_distr_r, H32, H8. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section Stderr.
  Context {St : Type}.
  Hypothesis FWE : fwritex_stderr_stmt.
  Hypothesis FLS : stdio_write_flush_stmt.

  Definition vfprintf_stderr_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (lo : Z) (canary : word) (m : mem) : St -> machine_state -> Prop :=
    fun st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ stderr_wfile m'
      /\ ssp_cells m' canary.

  Definition vfprintf_stderr_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (A VA : Z) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
           (lo : Z) (canary : word),
      let q := bv_unsigned sp in
      a0 = Z_to_bv 64 RSTDERR -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
      stderr_wfile m ->
      bytes_at psegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
      va_area m VA slots -> args_ok RSTDERR (q - 352) 80 m lo q (q - VF_FRAME) slots args ->
      printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
      stk psegs m lo q -> (lo <= q - VF_DEPTH) -> (GLOBALS_TOP <= lo) -> (q < 2^47) ->
      ssp_cells m canary -> mem_inv psegs m -> frm0 fc ->
      (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
      (q <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
      Monad.implM psegs (outsk OUT_stderr ps (FLUSH_stderr (St:=St))) ([], st)
        (fun _ bs ms' => vfprintf_stderr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m (snd bs) ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 0x1b874) fc None m (seg_rom psegs)).

  Theorem vfprintf_stderr_proof : vfprintf_stderr_stmt.
  Proof using FLS FWE.
    unfold vfprintf_stderr_stmt. intros until canary. cbv zeta.
    intros -> -> -> SF BY HF P1 VAA AOK PP FPC ST LO GLO QHI SSP MI FRM HA0 HA QVA VAHI.
    unfold VF_FRAME, VF_DEPTH, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (zb_length fmt) as LZB. rewrite LZB in AB.
    pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2. cbv delta [psegs] in SSP1, SSP2. fold psegs in SSP1, SSP2.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z m) as MU1.
    destruct SF as (flags & mode & e & wend & tail & FC & FL40). unfold file_cells in FC.
    (* [comment removed for export] *)
    apply (printf_model_outs psegs OUT_stderr (OUTFP_stderr (St:=St)) fmt args ps r (fun _ => FLUSH_stderr) _ _ _ PP).
    match goal with |- Monad.implM _ _ _ ?Q _ => set (QQ := Q) end.
    ienter.
    (* [comment removed for export] *)
    carve_frame 104%nat ST. rename FR into FRhi.
    destruct (stk_split psegs _ lo (bv_unsigned sp + -352) (bv_unsigned sp + -104) ST ltac:(lia)) as [ST' STP]. clear ST. rename ST' into ST.
    carve_frame 16%nat ST. rename FR into FRlo.
    do 12 zs. do 14 zs.
    lazymatch type of STP with stk _ ?mm _ _ =>
      destruct (stk_carve psegs mm (bv_unsigned sp + -352) (bv_unsigned sp + -104) 248 STP ltac:(lia)) as [_ [jB FRb]] end.
    replace (bv_unsigned sp + -104 - Z.of_nat 248)%Z with (bv_unsigned sp + -352)%Z in FRb by lia.
    lazymatch type of FRlo with rw_cells _ ?mm _ ?cl => lazymatch type of FRhi with rw_cells _ _ _ ?ch =>
      assert (FR : rw_cells psegs mm (bv_unsigned sp + -368) (cl ++ ([CB 248 jB] ++ ch)))
        by (apply (proj2 (rw_cells_app psegs _ _ _ _)); split; [exact FRlo|]; cbn [cells_size csize Nat.add];
            replace (bv_unsigned sp + -368 + Z.of_nat 16)%Z with (bv_unsigned sp + -352)%Z by lia;
            apply (proj2 (rw_cells_app psegs _ _ _ _)); split; [exact FRb|]; cbn [cells_size csize Nat.add];
            replace (bv_unsigned sp + -352 + Z.of_nat 248)%Z with (bv_unsigned sp + -104)%Z by lia; exact FRhi) end end.
    cbn [app] in FR. clear FRlo FRb FRhi.
    (* [comment removed for export] *)
    pose proof printf_core1_proof as PC1. unfold printf_core1_stmt in PC1.
    eapply evt_cut.
    { eapply PC1; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength;
        [ exact BY | exact HF | exact P1 | reflexivity | exact ST | lia | lia | lia
        | unfold ssp_cells, got_ssp, ssp_guard; split; [exact SSP1 | exact SSP2] | assumption | lia | lia | lia ]. }
    cbv beta. intros ms' P. clear PC1. unfold printf_core1_post in P.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m' & -> & MUc & WMc & MIc & STc & SSPc).
    rewrite !unsigned_lit in MUc, STc by lia.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m' MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.
    clear SSP1 SSP2. destruct SSPc as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2. cbv delta [psegs] in SSP1, SSP2. fold psegs in SSP1, SSP2.
    (* [comment removed for export] *)
    zs. if_lit. zs. zs. if_lit. zs. zs. zs. zs. zs. zs. if_lit.
    do 10 zs.
    pose proof towrite_proof as TW. unfold towrite_stmt in TW.
    eapply evt_cut.
    { eapply TW; clear TW; rewrite ?unsigned_lit by lia; [ exact FC | | lia | lia | lia | assumption ].
      rewrite unsigned_lit; [apply sflags_noerr_8; exact FL40|].
      pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
      unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
    cbv beta. intros ms' P. clear TW.
    destruct P as (x5' & x6' & x7' & c1 & c2 & c3 & c4 & c5 & c6 & c7 & x28' & x29' & x30' & x31' & mode' & m'' & -> & MUc & WMc & MIt & FCt).
    rewrite !unsigned_lit in MUc, FCt by lia. clear FC.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m'' MUc WMc; clear MUc WMc; try clear MIc end.
    fix_ret.
    zs. if_lit. do 6 zs.
    set (B := bv_unsigned sp + -352) in *.
    (* [comment removed for export] *)
    match goal with H : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _ |- _ => rename H into FRv end.
    apply (rw_cells_split_CB psegs _ _ [_; _] 248 _ _ [80; 168]%nat) in FRv; [|reflexivity]. cbn [app mk_CB_cells] in FRv.
    apply (proj1 (rw_cells_app psegs _ _ [_] _)) in FRv. destruct FRv as [APC FRv]. cbn [cells_size csize Nat.add app] in FRv.
    apply (proj1 (rw_cells_app psegs _ _ [_] _)) in FRv. destruct FRv as [AP2 FRv]. cbn [cells_size csize Nat.add app] in FRv.
    apply (proj1 (rw_cells_app psegs _ _ [_] _)) in FRv. destruct FRv as [BUFc FRv]. cbn [cells_size csize Nat.add app] in FRv.
    replace (bv_unsigned sp + -368 + Z.of_nat 8 + Z.of_nat 8)%Z with B in BUFc by lia.
    replace (bv_unsigned sp + -368 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 80)%Z with (bv_unsigned sp + -272)%Z in FRv by lia.
    replace (bv_unsigned sp + -368 + Z.of_nat 8)%Z with (bv_unsigned sp + -360)%Z in AP2 by lia.
    match type of BUFc with rw_cells _ _ _ [CB 80 ?b] => set (jb := b) in BUFc end. clearbody jb.
    match type of FRv with rw_cells _ _ _ (CB 168 ?b :: _) => set (jn := b) in FRv end. clearbody jn.
    pose proof (rw_CB_length _ _ _ _ BUFc) as LJB.
    replace (Z_to_bv 64 VA) with (Z_to_bv 64 (VA + 8 * 0)) in APC by (f_equal; lia).
    (* [comment removed for export] *)
    ileave.
    pose proof (printf_core_proof (list Z * St) RSTDERR B 80 (SINK_stderr B) TOPOK_none OUT_stderr (OUTFP_stderr (St:=St))
                  (stderr_sink_frame B) (stderr_sink_flags B) (topok_none) (FWE St B)) as PC2.
    unfold printf_core_stmt in PC2.
    assert (FR3 : 0 <= Z.land (bv_unsigned (sx32 flags)) 18446744073709551583 < 2^64).
    { pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
      unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
    eapply implM_bind.
    { eapply PC2 with (i := 0%Z) (slots := slots) (lo := lo) (VA := VA) (canary := canary) (args := args) (fmt := fmt);
        clear PC2; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, TOPOK_none, zlength.
      all: try lia. all: try exact I.
      - unfold SINK_stderr. cbn [fst].
        exists (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583)), mode', tail, jb.
        change (zlength (@nil Z)) with 0. rewrite Z.add_0_r. cbn [zb map app].
        split; [exact FCt|]. rewrite unsigned_lit by lia.
        split; [apply sflags_noerr_32|]. split; [apply sflags_noerr_8; exact FL40|]. split; [exact BUFc|].
        unfold zlength. rewrite LJB. unfold GLOBALS_TOP. subst B. lia.
      - exact BY.
      - exact HF.
      - reflexivity.
      - exact APC.
      - exact VAA.
      - cbn [skipn Z.to_nat]. eapply args_ok_vf; [exact AOK | lia | exact MU1].
      - rewrite FPC. apply Forall_nil.
      - exact STc.
      - split; [exact SSP1 | exact SSP2].
      - assumption.
      - exact FRM. }
    cbv beta. intros r' [buf3 st3] ms' P. clear PC2 MU1.
    unfold printf_core_post in P. rewrite !unsigned_lit in P by lia.
    destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & apv & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SNK3 & SSP3 & APC3 & Hr).
    unfold SR in MUc. cbn [app] in MUc.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m3 MUc WMc; clear MUc WMc end.
    ienter. fix_ret.
    pose proof SNK3 as SNK3'. destruct SNK3' as (flags2 & mode2 & tail2 & rest2 & FC3 & FL32 & FL8 & BUF3 & LEN3 & BHI3 & BLO3). cbn [fst] in FC3, BUF3, LEN3.
    unfold file_cells in FC3.
    clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2. cbv delta [psegs] in SSP1, SSP2. fold psegs in SSP1, SSP2.
    (* [comment removed for export] *)
    zs. zs. zs. if_lit.
    zs. zs. zs. zs. zs.
    ileave. unfold FLUSH_stderr, Monad.implM. cbv beta iota.
    pose proof (FLS St B) as FL. unfold stdio_write_flush_stmt in FL.
    match goal with H : stk _ ?mm lo (bv_unsigned sp + -368)%Z |- _ => destruct (stk_split _ _ _ (bv_unsigned sp + -368 - 1024) _ H ltac:(lia)) as [ST4a ST4b]; clear H end.
    eapply impl_ebind.
    { unfold Monad.implM in FL.
      eapply FL with (lo := bv_unsigned sp + -368 - 1024) (canary := canary); clear FL; rewrite ?unsigned_lit by lia; unfold OUT_DEPTH, GLOBALS_TOP.
      all: try lia.
      - exact SNK3.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - exact ST4b.
      - split; [exact SSP1 | exact SSP2].
      - assumption. }
    cbv beta. intros [[] st4] ms' P.
    unfold stdio_write_flush_post in P. rewrite !unsigned_lit in P by lia.
    destruct P as (z5 & z6 & z7 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & z28 & z29 & z30 & z31 & m4 & -> & MUc & WMc & MI4 & ST4b' & SNK4 & SSP4).
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m4 MUc WMc; clear MUc WMc end.
    apply impl_ret_intro. cbn [snd]. fix_ret.
    cbn [fst snd] in SNK4 |- *. clear SNK3 FL.
    destruct SNK4 as (flags4 & mode4 & tail4 & rest4 & FC4 & FL32' & FL8' & BUF4 & LEN4 & _ & _). cbn [fst snd] in FC4, BUF4, LEN4.
    unfold file_cells in FC4. change (zlength (@nil Z)) with 0 in FC4. rewrite Z.add_0_r in FC4.
    clear SSP1 SSP2. destruct SSP4 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2. cbv delta [psegs] in SSP1, SSP2. fold psegs in SSP1, SSP2.
    (* [comment removed for export] *)
    do 9 zs.
    (* [comment removed for export] *)
    zs. zs. zs. zs. zs. zs. zs. zs. if_lit.
    (* [comment removed for export] *)
    zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
    do 9 zs.
    (* [comment removed for export] *)
    match goal with H : stk _ ?mm lo (bv_unsigned sp + -368 - 1024)%Z, H' : stk _ ?mm (bv_unsigned sp + -368 - 1024)%Z _ |- _ =>
      pose proof (stk_merge _ _ _ _ _ H H' ltac:(lia)) as ST5; clear H H' end.
    pose proof (rw_CB_length _ _ _ _ BUF4) as LB4.
    lazymatch goal with A1 : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _, A2 : rw_cells _ ?mm (bv_unsigned sp + -360)%Z _,
                        BU : rw_cells _ ?mm B [CB 80 ?bb], FR : rw_cells _ ?mm (bv_unsigned sp + -272)%Z ?rest |- _ =>
      assert (FALL : rw_cells psegs mm (bv_unsigned sp + -368) ([C8 apv] ++ [C8 (Z_to_bv 64 VA)] ++ [CB 80 bb] ++ rest));
      [ apply (proj2 (rw_cells_app psegs _ _ _ _)); split; [exact A1|];
        apply (proj2 (rw_cells_app psegs _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact A2 | lia] |];
        apply (proj2 (rw_cells_app psegs _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact BU | subst B; lia] |];
        cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact FR | lia]
      | clear A1 A2 BU FR ] end.
    cbn [app] in FALL.
    release_frame FALL ST5 (bv_unsigned sp).
    apply evt_done. subst QQ. cbn [epost fst snd]. unfold vfprintf_stderr_post. repeat (lazymatch goal with |- ex _ => eexists end).
    split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRM'|]. split; [exact FOK|].
    split; [exact ST5|].
    split.
    { exists (Z_to_bv 64 (Z.lor (bv_unsigned (sx32 flags4)) (Z.land (bv_unsigned (sx32 flags)) 32))), mode4, 0, 0, tail4.
      split; [unfold file_cells; exact FC4|].
      rewrite (sflags_olderr0 flags FL40). rewrite unsigned_lit; [apply sflags_final_40; [exact FL32' | exact FL8']|].
      rewrite Z.lor_0_r. pose proof (bv_unsigned_in_range 64 (sx32 flags4)) as R4. unfold bv_modulus in R4. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R4. lia. }
    split; [exact SSP1 | exact SSP2].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Definition fprintf_gen_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (A : Z) (fmt : list Z) (args : list parg) (ps : list (list Z)) (r : Z) (lo : Z) (canary : word),
      let q := bv_unsigned sp in
      a0 = Z_to_bv 64 RSTDERR -> a1 = Z_to_bv 64 A ->
      stderr_wfile m ->
      bytes_at psegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
      args_ok RSTDERR (q - 80 - 352) 80 m lo q (q - 80 - VF_FRAME) [a2; a3; a4; a5; a6; a7] args ->
      printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
      stk psegs m lo q -> (lo <= q - FPRINTF_DEPTH) -> (GLOBALS_TOP <= lo) -> (q < 2^47) ->
      ssp_cells m canary -> mem_inv psegs m -> frm0 fc ->
      (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
      Monad.implM psegs (outsk OUT_stderr ps (FLUSH_stderr (St:=St))) ([], st)
        (fun _ bs ms' => vfprintf_stderr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m (snd bs) ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 0x1b184) fc None m (seg_rom psegs)).

  Theorem fprintf_gen_proof : fprintf_gen_stmt.
  Proof using FLS FWE.
    unfold fprintf_gen_stmt. intros until canary. cbv zeta.
    intros -> -> SF BY HF P1 AOK PP FPC ST LO GLO QHI SSP MI FRM HA0 HA.
    unfold FPRINTF_DEPTH, VF_FRAME, GLOBALS_TOP, STATIC_SPLIT in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (zb_length fmt) as LZB. rewrite LZB in AB. unfold zlength in *.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2. cbv delta [psegs] in SSP1, SSP2. fold psegs in SSP1, SSP2.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp)]%Z m) as MU1.
    destruct SF as (flags & mode & e & wend & tail & FC & FL40). unfold file_cells in FC.
    match goal with |- Monad.implM _ _ _ ?Q _ => set (QQ := Q) end.
    ienter.
    carve_frame 80%nat ST.
    do 17 zs.
    apply (proj1 (rw_cells_app psegs _ _ [_;_;_;_] _)) in FR. destruct FR as [FR VAC]. cbn [cells_size csize Nat.add app] in VAC.
    replace (bv_unsigned sp + -80 + Z.of_nat 32)%Z with (bv_unsigned sp + -48)%Z in VAC by lia.
    pose proof (rw_cells_bytes_at' _ _ _ _ VAC) as VAA. cbn [cells_bytes cbytes] in VAA.
    change (le8 a2 ++ le8 a3 ++ le8 a4 ++ le8 a5 ++ le8 a6 ++ le8 a7 ++ []) with (u64s [a2; a3; a4; a5; a6; a7]) in VAA.
    (* [comment removed for export] *)
    ileave.
    pose proof vfprintf_stderr_proof as VF. unfold vfprintf_stderr_stmt in VF. cbv zeta in VF.
    eapply implM_post_evt.
    { eapply VF with (A := A) (VA := bv_unsigned sp + -48) (fmt := fmt) (slots := [a2; a3; a4; a5; a6; a7]) (args := args) (lo := lo) (canary := canary);
        clear VF; rewrite ?unsigned_lit by lia; unfold VF_FRAME, VF_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength; cbn [length].
      all: try reflexivity. all: try lia.
      - exists flags, mode, e, wend, tail. split; [unfold file_cells; exact FC | exact FL40].
      - exact BY.
      - exact HF.
      - exact P1.
      - exact VAA.
      - eapply args_ok_vf; [| | exact MU]; [|lia].
        replace (bv_unsigned sp + -80 - 352)%Z with (bv_unsigned sp - 80 - 352)%Z by lia.
        replace (bv_unsigned sp + -80 - 368)%Z with (bv_unsigned sp - 80 - 368)%Z by lia. exact AOK.
      - exact PP.
      - exact FPC.
      - exact ST.
      - split; [exact SSP1 | exact SSP2].
      - exact MI.
      - exact FRM. }
    cbv beta. intros [] [b4 st4] ms' P. clear VF MU1. cbn [snd] in P.
    unfold vfprintf_stderr_post in P. rewrite !unsigned_lit in P by lia.
    destruct P as (y5 & y6 & y7 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SF3 & SSP3).
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m3 MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.
    clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    change psegs with psegs in SSP1, SSP2.
    (* [comment removed for export] *)
    zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
    zs. zs. zs. zs.
    lazymatch goal with FR : rw_cells _ ?mm (bv_unsigned sp + -80)%Z ?hd, VAC : rw_cells _ ?mm (bv_unsigned sp + -48)%Z ?rest |- _ =>
      assert (FALL : rw_cells psegs mm (bv_unsigned sp + -80) (hd ++ rest));
      [ apply (proj2 (rw_cells_app psegs _ _ _ _)); split; [exact FR|]; cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact VAC | lia]
      | clear FR VAC ] end.
    cbn [app] in FALL.
    release_frame FALL ST3 (bv_unsigned sp).
    apply evt_done. subst QQ. cbn [fst snd]. unfold vfprintf_stderr_post. repeat (lazymatch goal with |- ex _ => eexists end).
    split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI3|]. split; [exact FRM'|]. split; [exact FOK|].
    split; [exact ST3|]. split; [exact SF3|]. split; [exact SSP1 | exact SSP2].
  Qed.
End Stderr.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma forall_range_b : forall l, forallb (fun c => (0 <=? c) && (c <? 256))%bool l = true -> Forall (fun c => 0 <= c < 256) l.
Proof.
  intros l H. rewrite forallb_forall in H. apply Forall_forall. intros c Hc. specialize (H c Hc).
  apply andb_prop in H. destruct H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

Lemma vf_to_diag_post : forall St ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m (st st' : St) ms,
  vfprintf_stderr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st' ms -> st' = st ->
  fprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st tt st' ms.
Proof.
  intros until ms. intros (x5 & x6 & x7 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x28 & x29 & x30 & x31 & Ft & fc' & m' & E & MU & WM & MI & FRM & FOK & ST & SF & SSP) Est.
  exists x5, x6, x7, a0, a1, a2, a3, a4, a5, a6, a7, x28, x29, x30, x31, Ft, fc', m'.
  repeat (split; [assumption|]). exact Est.
Qed.

Theorem fprintf_diag_proof : forall St : Type, @fprintf_diag_stmt St.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_F_fprintf ()) [] "#&yqp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3p200g0000S10g001YS11g002<S12g002ZS13Q!s%1g003?S14O1O1S15O1S16!s2%7O1S18O1S19O1S1:Q!s%|g003dQ!tq$4PS1;!th$!t`&<O1Q1:O2Q11Q12Q!td%=!s;$g0055!s>'6O1S1>O1S1?O1pB1000fSg005WS1@!sS%65g0085g00:8f5O1g00<1S1AQ1:fNg00<KS1BQ19g00=1S1C!vH1;!s%-!s8/!s/%!vR$!s$=S1DO2O3g00=OS1EfYf7fNfMf5g00?ES1FQ19fWO2O6g00?og00AOS1Gf8f6Q!sC%XO2O4g00C7S1Hf7g00CSS1I!sD&YO2S1Jg00D0O2O2Q1Hg00EjS1Kf8O2g00G^S1L!sS&[!s8$H:S1MQ!u\&!w3&N!s6$!u]+<O1S1OO1S1PO1S1QO1S1RO2S1S!sh%Wf<f9!s1$JIQ1Gf=!s2$Kkf?!v{$MIS1TQ19f_!s>$N<S1U!th%NWS1V!t\&_O2S1WO2Q1LQ1Wg00O5Q!z0%XO2!s_$O^S1YQ1YQ1@!tu%Zg00P>S1[g00QaS1\!sC'fdO2S1]Q1Gg00RAS1^g00RaS1_Q1]g00TNS1`fdO1Q1^f0g00VES1afdO1O5g00X=S1b!sr,g00X]S1c!s5%@O4Q1^Q!t;-eO2S1dg00Y=S1eg00ZDS1ffgfefdfcfbf^f]fTfSfRfQfPfO!x`$LfKfFfBfAfDg00\@S1g!sw+gf1O3f0OGi203ms'pB0120i212bs!s2$1pB00!~A$\]S1hg00^=S1ifbfaf`f_!t?$\f[fZfYfXfWfVfU!tO8JfIfHfGfFfEfDOOfCQ!{_$Q!{Z,;!{c73!{`74!{`A!s$$2S1jfBg00_]S1kQ1:O1S1lfAg00`?S1mQ1GO1O7O7S1ng00aig00cUS1o!x8%e8S1p!sJ$!wE$^!w@%qg00f\fe!v]'Q!x\$h?feQ!wz'1O3!sD'g00ijffQ1Nf0!sF'O4i223buf!v{$2fAO6Q1qQ!x:$kSS1r!x:MfCg00mQS1sQ1gQ1^!x:+I!x3'31p!s1$3!t1$rff!t#&a!wz$!wj7EfAf@fC!vW$n1S1tQ1^fff0O3!t2&!s2$OH!s}'hQ1i!sy&!x{ZOOfDQ1jfCQ1lfBQ!w_+S1ug00nNQ1Gfef1!v~+AfeQ1eQ!vGQQ1sf1!v8/42!{Q&4Q1ug010GQ!xh$Q!xc&g011mS1v!xk%Q1!~C$wO1S1xQ1_Q1dQ1`fe!~3%1Q1a!s2%!~#,!x~,AO4O6S1yQ1x!u-$Ug013SS1z!t%'!~;,gO2S1{O2S1|Q1|!sT$ffifgff!u`$`f_!vo8HfDfCfFQ!~4-i!wt%!t'/iO2S1}f1O3!~N%!v$%!x6%S1~!v=$4Q1vQ1|p-0f1g0155S20Q1Afh!t&/h!t&5hO2S21!y0$3fDO3i251ri261qn10112500020010126O2!tH-5Q1zQ1w!s%$!xBV!te/g!te'{!uZ%S22!x_,!u]%O2!x[%5Q!xX$o!x['!wa$xQ!x\,!uP,fO2O2S23p-0f0Q!v+%g!tE:!uu%CO3!uk5!uc'y!uf1!#7_MQ!uE$G!uE77I!|/1O4f0O:!uH&23!z4%Q!z/+21O2S24Q24!tR&jfh!yz&af`!}k8IfEfDfG!un/j!xt5jO2S25!wD'6!y{427!y{,24!y{$!vp&i!zz8}!vp&E!vp7O2!uH,1}O2S28Q28!y\&kfi!uJ&bfa!#477JfFfEfHfG!y\2k!uM5kO2S29!|G+!yh0S2:f2f1O4!#D+$pB1120f0!w9-|Q1~g019GS2;Q1|O!ux%20O2!sH&24Q27Q2;Q24O1f1!sC$!s>$8Q2:!s>$8O1f2O4f0!x2-5O2S2<Q2<!x2&lfj!uj&cfb!#6{7KfGfFfI!uc/l!uc5lO2S2=!#3+92>!t^$<O1f3!tv$g01:mS2?!tg-=O2S2@Q2@!wQ&nflfk!tk$efd!#8h7MfIfHfKfJ!wQ2n!tl5nO2S2A!wQ9!ti$@O1f5O4ei272H!#3o$7i282H1!s2$8!z?$2n210100!y`%!s/$00i292H!sq%9!s}%!x&$!|@&!x?,2<Q2>g01;IS2BQ2<f1O2!{;%AfjQ26fFO3!zZ/29O2S2CQ2C!v/&m!v,&h!~V$!#;o6LfHfGfJfI!v/2m!v/5mO2S2D!v/;BQ2Cf2O!z_8^!wt%!~{4AO2S2EQ2E!yo&pfnfm!x2$gff!#=t7OfKfJfM!tx/p!tx5p!tU$!yl8F!tx$EQ1b!tP%!|`%S2G!vx,n!y/72AQ2G!sy$J!w:1!tE-oO2S2HO2S2IQ2I!wI&qfo!uL&hfg!#@B7PfLfKfNfM!wI2q!uO5qO2S2J!~};K!uR$I!uR'Hf3f2O4!wY5!s+$3f0Q29!}E0!z7-EQ!vH4Q1s!vI%L!vIFL!vI12IQ!tl4Q1s!tm9f0!vp,!yI4JO2S2MQ2M!yI&sfqfp!w%$jfi!#DE7RfNfMfP!tx/s!vx5sO2S2N!yL9!u/$M!u/'!#3A$!#B\+q!yY%O4S2O!v8,q!x872JQ2O!t0$M!v8%U!y^8rO2S2PO2S2QQ2Q!u_&tfr!ua&kfj!#G$7SfOfNfQ!tG/t!u_5tO2S2R!u_>Q!u_'P!u_2r!yf&4S2S!w|%Q1Afr!t>/r!u_'PQ2S!t0$NO3!x+-NO2S2TQ2T!|'&ufs!uM&lfk!#IO7TfPfOfRfQ!|'2u!uP5uO2S2U!#4N=T!uP'N!uP2sf4f3O4!zK$!#;C2RO2S2VQ2V!wN&vft!u'&mfl!#KT7UfQfPfS!t|/v!t|5vO2S2W!wN>V!t|'R!t|2tf5f4!t|&3!wK%u!v972U!sh'U!sh2uf6f5!sh$3O3fQO3g01<o!uQMfRf6f5f1f0OJ!vI-WO2S2XQ2X!xL&xfvfu!sz$ofn!#ER'!sz/W!sr$UfT!xL2x!vN5x!#7z,!xI5X!ua'W!ua2vf7f6!vK&5O4e!sZ$7!s+$!#=7=!sF$9!t4-4i2:1b!s1$:!s]%i2;1li2<1sn2001123!sg%12;12<!ti%i2=1un0112=01010!#>W$=!tF'!s]1=!sW$>1a!sK$>f0O1i2?1e!#Ee$?0102011112>!sG$5O:O8Q1q!wC%ff!w:&h!#N~%c!w&$!#Ro6GfCfBfEfD!w:'^fh!#Tz&Q1r!#OjLfEQ!#Ta$if2!#Ta'!s2$f1OI!#>B6fj!tt&!#DpKfH!tt,l!xR%fl!#6o%!u$+!#@tO!u$$m!sq&m!#5%$S2Y!u7+mQ2Y!u85!s+$<f0fi!u8&!#IlU^fk!tE&k!#<:%!u9%f0i2@2H!#Uy$@!z3/!yQ-0!yQB!z0%>O:Q1[feQ1GQ1^g01>ffef1O2fAQ1rfe!}7+\f[!#Xv7Df@f?fBfAOFQ1uO7S2Zei2A1!#Yz$Ai2B2p!#`9$BQ1ZQ1nQ2Z!vF-Bg01@Rfdf=f<O3g01BK!#bl$0Q1Ef0fC!wd$A!#dH%cO2S2[O6Q1[fg!u%+DCS2\fg!u+$C!#TUQOF!#[l%!#3s6!#[pKOOfFQ1jfEQ1lfD!#[l,2]O7i2C2DA!ud$Cfd!#3n&Q1Eg01EhS2^f0O1fD!t<$B!u_&dO2S2_O6f4g01GQS2`f1O1Q1UQ!#kc$\!#b}$g01I;S2aO2S2b!v]$JlS2c!t2$?O1S2dQ2d!#Zs$KFS2eQ1GfF!t1&\O2S2fg01LiS2gQ1?g01MFS2hf2O1g01NoS2iQ1?!t8$>Q1VO2S2jf0O3S2kO3O4!s~%OOS2lQ1@!s%$UQ1LQ1Vf0O2Q1Lf0!#dm,8O1O1S2mO1S2nO2O2i2D1c!y/$DS2o!~o%!#j'$1P0S2pg01PPS2qg01PmS2rQ2rQ!t~$QJS2sQ1@f2O2S2tO2!t4$4O1O2S2uO1!s5$6O1S2vO2Q2sQ1?f0O2S2w!#Aw%LQ2tQ1Ig01S0Q2nO2S2x!sA$g01TWS2yQ1H!t<$uQ2wO2fDO2Q1H!vU&fO2S2zQ2f!#ml$U!s@$K!s6$!s]$uQ1SO2!s$/i2E5slack!uc$EO2S2{Q1[Q1}!{$%Q1_!s2$`fiO1Q1^Q2`f2O1Q1afiO1O5!#:;-i!#Y>'EO4S2|!sU$5!#?O%!#SlX!#7p%!#?5-!#js%S2}!|'&!#8-&!|/XOOfHQ1jfGQ1lfF!|'/~O7f0!{8&^Q2bO3Q2cQ!zs'Q!zn%IQ1WQ!z_$Q2hf5O1Q!z=+Q!z8%2of5!yT'Q2pQ2q!x+$r!s_$!y@$5O2S30!y@031O1Q!y8%!y-,30Q!xy&Q!xt+31!xt%G!xt/iO2S32Q1W!xt1!#ql$HQ31!xt4!xk+3!u[7J!s~&`O2S34!ue,6!ue96!ue834!ue&6O2S35!ue16!ue75!ue66!ue%H!ue/jO2S37Q34!ue134!ue&6!ue:S38Q1[Q2D!{P,2DQ1`fm!{P+6!{P%m!{P3m!{P+IO4S39!sU$A!#UM_!{P>3:!{P&!#>V&!{XXOOfLQ1jfKQ1lfJ!{P-3;!{P$!x`/!#yq&bO2S3<!x`,8!x`98!x`9<!x`&8O2S3=!x`1>!x`7=!x`6>!x`%J!x`/lO2Q3<!x]2<!x]&>!x]4S3?!uQ,MQ2[!uG,9O1Q!#9?$2j!#H^$O4S3@!uT09!uT82[!uT&9O2S3A!uT1B!uT+sQ1?f!s:$C!u^,A!u^6BQ3CO2fK!u^/mO2S3DQ2[!ua12[!ua&B!ua2S3E!{8$J!{8-JQ1`fq!{8+:!{8%q!{83q!{8+MO4S3FQ!#S9%!#T[]!{8?G!{8&!#\;&!{@XOOfPQ1jfOQ1lfN!{8/H!{8%!x_$O!vk&eO2!xf,;!xf/3!xf'I!xf0<!xf9z!xf&<O2S3J!xf1K!xf14O2S3L!xf,J!xf6KQ3LO2fN!xf/pO2Q2z!xc2z!xc&K!xc4M!u,0=O3S3N!u06!t&%gO2S3O!u:&=O2S3P!u:1Q!u:15O2S3R!u:,P!u:6QQ3RO2fO!u:/qO2Q3O!u:13!sH&3Q!u:0S3S!zu$U!zu-UQ1`fu!zu+>!zu%u!zu3u!zu+QO4S3T!#S;&!zu$!#T_K!#TZ/!zu?U!zu&!#[,&!z}XOOfTQ1jfSQ1lfR!zu/V!zu%!x8'?O3S3W!x8637!x-&@O2S3X!x-1Y!x-18O2S3Z!x-,X!x-6YQ3ZO2fR!x-/tO2Q37!x-27!x-&Y!x-2[!z,<kO2S3\!t}&AO2S3]!t}1^!t}19O2S3_O2S3`!u$']!u$6^Q3_O2fS!u$/uO2S3aQ3\!u'2\!u'&^!u'-S3bQ1[!#Z/-yO2S3c!z@,3cQ1`fy!z@+B!z@%y!z@3y!z@+UO4S3dQ!#[-0!}l$!zL$|fzfyfxfw!yT$!yD7[!y6$Y!zL/|!zL?e!zL&w!{N+!zTVOOfXQ1jfWQ1lfV!zL/f!#G#$!z92D!x:&C!w+%!x7'!x41;!w&%g!x1&!sX%DO2S3h!x;5!yE/nO2S3iQ3h!y;1j!s~&<O2O2fV!xd/xO2Q3i!xa2i!xa&j!xa0k!t]0EO2S3l!t]$S3m!t`<oO2S3nQ3l!t`1o!t`&=!t`$W!t`/!y`$pQ3n!tc2n!tc&o!tc+S3q!zD2}O2S3r!zD-rQ1`f}!zD+F!zD%}!zD3}!zD+YO4S3s!zD2~!zD'p+01Af~f}f|f{!yO$!y?7_!y1$]!zG-!s^%!zJ>t!zJ&{!{L+!zRVOOf\Q1jf[Q1lfZ!zJ/u!zJ%!x&'GO2!x#&v!x#<rO2S3w!sW&H!zl1S3x!x-&@!x-$Z!x-/|O2S3yQ3w!x-2w!x-&x!x--z!tM<sO2S3{!tM&I!tM3|!tM&A!tM$[!tM/}O2Q3{!t,%}!tM-{!tM&|!tM&S3~!yS1p+01BO2S40!yV,40Q1`!s?%!yY'J!yY$!s:&!y\0!s:$!y_+]O4S41!y_1p+01C!yb/E!s8$!s_$!y9$p+01@!xs$!xc7!#fD$a!yn2E!yn>42!yn%!s~%!zv'!yyVOOf`Q1jf_Q1lf^!yq-43!#<c$!x213a!x$&K!x$1!w}&C!w}$]!w}-!to$O2Q3a!wb$44!x$,!xE%vO2S45!sX%!t2%45!t2&L!t22!xN&46g01U1Q1Gfa!sk&wO2S47!#FE+M!#FE-EO3O3S48fAO5S49!tO'VQ47!tE+47g01VZS4:g01W:S4;Q1?Q48O2!tH%MQ!$J3%8O1S4<O2S4=!t[%>g01WZS4?fNO1Q1Ag01YVS4@Q!si%2hfN!si$4;Q1@fNO2O3S4Ag01Z5S4BQ!sO,!u2'O!u2/GO3S4CO3O2Q4@!u0,!ul%zO2S4DO2S4E!u='DQ4:f0!t?%!to$i2F1n!yQ$Ff1g01ZQS4F!tj,O!tj+?Q4!x+$S4Gg01Zh!t\-!tO$6S4H!tO,3p!vY+3pQ4:Q4G!tC-S4IQ!uR0hfP!sE%!u:4{O2S4J!wN,J!ss$Ff0!sa'!v$'IO3S4!z4$!t7-!uO&!sS%@fPO2S4Lf1O6S4MQ1UQ!v71Q4FQ4L!t#3HO3!s|2S4NfSp+01Gp+01F!~-+D!~38!}3XQ2ag01[GS4OQ2ig01]6S4Pg01^cfQO1Q1cQ4PO1O3S4QQ2`!s:$2r!z@$!$K>'4O1O1S4RO1S4SO1!|C&QO2S4TO2!#jh%Mf_g01`PS4UfeQ2aQ4OfWg01bES4Vg01b_S4Wg01c?S4XO2S4YQ1AQ!s9%_S4ZQ1GQ2aQ2hQ4OO1O3Q4XO3dg01eFS4[!sR$!xT-QO1O2S4\!wV&!tZ$]O3Q1AQ1@!wH$\O1S4^!s1$]O1S4_O3S4`g01emS4a!y7$@!s|%O1Q4:!s`%O1!t4$@g01fR!ss+f1!sI$!{U$!t1$4@f1f0O3g01fo!#pQ$O3i2G1y!y>$Gi2H1x!s1$HQ4\Q4^Q4V!sq$^O2Q4]Q4_!s7'_O2O<f2O4S4bQ4`Q4[!{a-yO2S4c!{d'y!yo'!uh$RO2S4dg01gRS4e!v7%fJO2S4fO1S4gO2S4hO1S4iO2S4j!z/$S4k!#<>$!s{/2r!s~$dO1S4l!s4'!sj$m!#E3,2!zr-ng01h1Q4cQ4k!sq01@f!#93$!{p%!#M\$r!#lV%!sn$!sD%S4oQ4mO1S4pO2S4qO1S4rO2S4s!t2$g01hZ!t,$cQ4Vp-0Q4cO2Q1A!s1%Q4cO3eO3Q4a!#mo&H!tI/!s4$Q1@g01i@Q1H!wf&!#{r$G!w\'jQ4sg01i^S4t!sm'!s%-2r!sy0!s18!sJ$!x4$V!t=%jD!tH+jgQ2r!tH&4O2i2I1m!s]$!$#Q$FQ3y!x@$!xt$3yO2Q4iQ4rg01kKS4u!z]'!t,%:!z^$!tR84!tL&!#74'!s>'hQ4qQ4t!{5%!su/g01l0!sz&4:Q2rg01lPQ4dQ4l!sr'lO2Q4gQ4pQ!tY%!se+4e!s`'og01m3Q4fQ4m!s]'mO2O<OBO<OBQ4=!s%$!s?%=!x,$!s1%Q4=O3eO<O6f1O4S4vQ!yg$mWS4w!~>,S!~>%xO1S4y!#<4&:Q4x!s>%zQ!sS'fLO2S4{O1S4|!sN-{!sN%}!sN'@fUO2S4~O1S50!sN-~!sN$51Q1cg01n<S52O1Q1YQ5!#u=$nhS53!~w$g01oFS54!s3+dS55g020HS56!s;&213S57Q1^Q1^g021RS58g0222S59!wA$22]S5:!vk$VO2S5;g023@S5<Q!s<&!$aD-3!s+4;!#v#&5=!$[;4S5>O2O4Q1sO7g023gQ!tf&Q58O2S5?g024If0f2Q!#6z+25;f0f!~<$!#6m$25g!tm%f1O3O4S5@i2J4__ffpB212Ji2K8__varmap!s8$Ki2L5__wit!s5$L!v{&5>O2f0i2M7__arith!sD$Mi2N5cstr1!s5$Ni2O!s5$0!s5$Oi2P4cstr!s4$Pi2Q3AB!sA%Qi2R4LZS!s4%R!t3&2aO2eQ1Ag026FS5!s-$lS5Bg027RS5CO3Q4BQ5AQ5!s+%Ap-0f0g0288S5DQ20Q5Dn0112D0003!$0y,?Q2?Q5Cf0O6Q5Dg028US5EQ5Df0O2!tQ$A!#4y%5F!#5V%2!#F/%Q4O!#6+'d!wP$94S5GQ4O!w=/:jS5!#4V'2;Fg02;d!#{b%g02<Af!#yr$!~/&DS5IQ4O!#;\&O2Q4Yg02<^S5J!#s65fQ3y!#Cn+R!#mJ8R!#mJ8y!#=u%R!#G:0S5K!#mG5!#:D%!#NB/5K!sH$S5Lfd!#Hn1GO2S5M!sY$!s[/5LQ1D!#Bx'1D!#?d&!$d&&4S!{L/NO2S5O!sk8IQ1IQ5M!sf13Q1<!s`%P!s,%QO1S5RO2S5S!sP43Q1O!t;/TO1S5UO2S5V!to+5VQ5RO2!tP:!s{6P!sx/WO2S5X!ss,X!vs%!ss'HQ5!#h-2!s$%!xv$ES5YO2S5ZQ20g02=9S5[Q2dQ5YfIQ5J!xm&eQ4J!xm,QO1Q4K!~'%\!xp0QO3S5]!xs64JQ4_!xl1!#a\'4:!#6w%IO2O1S5_O2S5`!x~,4JO2S5a!y%1^Q!sN%bfc!y%2FO2S5c!s\&dO2S5e!vp-b!y/+5O!sJ&fO2S5g!sJ1!xf%c!w]$S5hQ!wx%i!w',i!wx%!sh%jO2S5k!sh35hQ!wb%l!s],l!ui&!s]$mO2S5n!sW$!#cO$S5oO2S5pO2S5qO2S5rO2S5sO2S5tO2S5uO2S5vfEQ5JQ5]Q5ufA!s1$`Q5tf=!s1$aQ5sQ!#D$%vQ4nQ4yQ4zQ4|Q4}Q50Q51p-0Q1@Q1cQ!#:802=SS5wQ1@f!we$xQ!#:8'2>1S5y!#8K+!#:-%Q58g02>US5z!sB7Q55!s=99Q1@!#:<,3!s%L!#:T'5O1S5{O1S5|O1!s$AS5}O2Q5<g02?9S5~!tD$4O2S60!#:x%S61g02?\S62!t~7f3O6O7S63Q1kQ1^O1!uNB;g02@@S64Q!t0+O8Q5?Q5@!#;6$!#;&$!#:y$i2S4__x!#Dx$Si2T4__p!s4%T!wn'!|Z$5}f0O2S65!wc$66!$4f%1O2!$::,S!s+$T!#f`%!#]O+p!#\4%67!|z'@fW!|z$68!}J069!zE%6:Q67f:O3!#<Q$S6;!#<K$!#<B$!#<:$!#<3$!#<'%5JQ5eQ5r!z8Ag02@gS6<Q1NQ1RO2S6=!~A&1NO2S6>Q!#Se%RO2!s?'S!uX-000S6?!sK'!sY$@!#4e$AOS6A!s}%f1O3!#\X$i2U2H!$EB$US6BQ!sS$!sd'!s~/!sF$Cg02B3S6D!#oU1p!#^^%!vX+X!#YO&!#jF+S6E!~6$S6F!t-&6E!#4D%V!s?&G!s4'p!t-6E!t-/Z!t-7H!sm$!v&3IQ!vk%4<O2S6JQ!v`+4<!v`+4=!s\3K!v$&!vP%4<!vP,!vJ'L!vJ0!sh0!sF$Mg02Bd!u?,5c!u5,[!u55!uy&Ng02CE!#I,%2vQ1VO3S6OO1!s9'!su+M!su,\!v+7PQ2rg02C^Q2vg02D;S6QQ6P!vB&Q2p!s3'S6RO2O3!up'Sg02DX!sC,T!vB&2vO!#g<'!wi:H!wi/]!tc7U!s{&V!wA%6V!wy0S6Wg02E?Q!sN+XQ1L!u}&!#A3&2v!tK9I!tK/^!tK7Y!s{&!#il%6Z!s}$!tK,[g02EfQ!sN+\Q6O!w=&6Q!t@6J!t@/_!t@7]!vT&V!v},^g02FLQ!sA&S6_!t3,!uM8K!t3/`!t37`!t3%6`!t3,aQ2?g02G2Q!sD&S6beS6cQ6bQ1!#S|1!#;%3H\S6d!uk$!s+$!#;5$4O2f2Q!#NS%O4S6ef1!sG05O2S6ff3!sJ,O4!#;d&Q!#;_;I:S6g!#;_Sg02I^S6h!ts$!s+/0Q!#:[%3!#7T'iO3!#<6,!vS%3S6j!sP';!s;-kQ5<!s>'!uF$l!#:;%!#:mA!sX%<O2Q5<!#:p,7S6m!#;W'6m!#;$<!#:x&V4__x!#EI$Vi2W4__x3!s4$Wi2X4__x4!s4$Xi2Y4__x5!s4$Y!x=1@!#lA1f0f!yH0S6nf2O2f3!{k$f4f!%5`$!s[21f!#KM06of3O2S6pf!$>\$f5f1!#6i/!#<G&V!s+$W!s+$X!s+$Yf0!{4,WO2S6qft!#FN+Z!{'%r!{K,b!s8%s!s\,MO2S6tfFO6!#<Z$!#t$7p+01LO2S6u!sq,a!|>3!tF,Y!sA%S6vfsO!#GC0VO2S6wQ6uO2O2ei2Z2H4!tG$Zi2[2H!#>/$[!s+$7!s+$8!s+$9!s+$AS6xi2\7__sat1!#Ql$\i2]!s7&!sc%]i2^!s7&!t$%^i2_!s7&5!s7$_i2`!s7&!uk%`!s+$!#?D@gQ5q!#FVC!#FY8Q!#FJ+!}d:Q!#Cd,!}j:!#DK94O6S6y!|RA!}w%!}_&DO2!s1&5NO2O3!|e2!|WC!#DI$i2a4__p!|]%a!uo,66Q2yf3Q1HQ5O!{+:T!s+$a!#DS'69!yO,O!yj'DO2Q!#D3&!x4%MS6z!wmFkQ5p!wmAQ6=Q6?Q6BQ6CQ6FQ6IQ6JQ6KQ6LQ6MQ6NQ6SQ6TQ6WQ6XQ6[Q6\Q6^Q6_Q6aQ!#8572iQ52g02JAg02JmS6{!#6F$KVS6|Q!#bB%eQ4eg02L?S6}O1O1S6~!ua$!sS$Q!sN%6~O2Q!sY+!sN$2O3O3g02L^O2!yn'O3S70!ys+!#9F%!#9&,!#8s$f3Q6fO4O4S71!z=C!#7%E4RO2S7!#L8%MJS73!tE$l!#M_85T!#Lp,74O2S75!#ZM$sO7S76!#L:+!{v:!#:WTQ!#9Y$72!#9NG6l!#9F277!}9C!tLG!v4$!v:25!vY$8O3S79!s9'UO2O3S7:!t{I!}w$7:Q78!}g6!}iHV!#;2$!#;&$!#:z81Hf4Q1If3Q74O2O2S7;!#8[%6pf5!#:q&!~3$S7<!#:t2!#;<%!#8[&f!xb$=!#Wo$f5!uz&>!#Wn$7?O!#W7&7?!sA$f2!#J{2!#;>BftQ6qQ6rQ6sQ6tflfFO7S7!u{%!#:c&6v!#Y?%6w!tO&A!tO&B!tO,B!#Y?$!#:0%!sf$Z!s+$!#9|<7C!s/$\!s+$]!s+$^!s+$_!s+$!#9EFnQ5o!#4V~!#4V6!#3;,!~qE!}ZE!|?o!{~+W!{~%D!{~OD!sc&2v!#:o7!|-k7;Q!{]+!{@%7>!#_G$7E!ye,!#T7$!{6SQ!zx87A!t-&F!t-,F!#KX%!zmOG!s/$!zm[!#`[G!#A'4!#L/-2O2f1!#LP,7H!#:0C!#`a8!#@yCj!#:?%mS7IQ!#A++NO2S7JQ12Q1Q!#</$K!#:''LO!{/,7L!yDNT!us-Uf!#RV$n!#i`%!s3$o!#[,2!xn/!#^e%5}Q67O2Q68!#@|07M!w]AO4!s$1Q1UQ!#j'$!#iv;T!#K=/7N!$GF0IO2S7OO2!si$!#ic07NQ7OO2S7PfcO2Q5dO!#m:,7P!#E'%f!s<25iO2Q5j!s<3lO2Q5m!v@%7N!#m/7S7QeO4Q2?O4g02NPS7RQ1D!#ij$fefcQ5cQ5lQ2iQ1:f{!s-&z!s-&y!s-&x!s-&w!s-&vQ1c!%UM$7SO3!s$,Q4QO9S7Teg02PDfQ!#7<A1!#IUV!zrA0Q64!#5_%!#{z5!s%m4RO1!s$[S7U!#JW'2nO2!#CS,V!|L,V!|LC!uT$Lf0Q1IQ7U!$sR$7!%_`$f1Q7W!|<1f0Q68f?O2!{z'X!{zAQ1LQ4T!$HT$7YeO2Q4VQ1YQ1\!s%-@Q1@O2!s'2S7Z!$8H$7Z!|'%[f\!xwF!xz5!#50E!xzB!#;['6iQ!#G[/\!w-,\!#4THS7]!tu'H!w:$f1!#Cb%Q1Hf1Q1If2!s7&!#4S4S7^f0Q6ufifa!#kO'7_!wHB!|Kv61!#?N+1!uoCS7`!vZ$5!#6Z$!#n_2S7af0fif`!yj,b!uH~!uH:!~mG!#:>+c!xf,c!uuEd!|q,S!|f'!#9|2S7e!xI%_!u},f!u}B5Jg02R?S7gQ1Gfeg02ScS7hQ2ig02USS7ig02W6S7j!%&H&2XYS7kO2!|g&i!#<f$lO4S7mQ!sm&Q7kQ2iQ7iQ7jfb!sP/O4S7ng02ZKS7oQ7mQ7nfXO3g02ZfS7p!s8,O4S7qfWfVQ!$-7$1!#wy<2m!#5,4rO1S7sQ2aO2dQ!$-y-!#^#&!$-|$!#^$&3!s%?5QO!#6;9tO2dOl!$Rz4IO2S7u!$Rz+7u!$Rz%IO!$Rz&QO!$Rz&I!$Rz5I!$Rz'dO4S7v!sn$!t10JO!$Rz,L!s8$!s_$p+01Hp!$H8&!$H%$!$Gk7jfffe!%a&/!sp$!$S$=7w!$S$+!$I>tOOfgQ1jffQ1lfe!$S=,7xO7ei2b2AB!zs$!~8%bi2c3LZS!s3$c!s9'd2G!$4^$di2e2DJ!s2$e!%?U'110!%?U5Ai2f3LEN!s3$f!%87'!sS<g3SLK!s3$g!sSEh2HF!s2$h!sREi2BY!s2$i!u$C!s+$E!sx712H!sx-j3Ha!#~6$j!tM=O2Q1[fh!zm&2\fhQ2^f1O1O2fD!%@iQOFS7y!$`/%!%/R]fHOOfGQ1jfFQ1lfE!x}/zO7!%D{$Ci2k5argv!ue%kf0!#7U$1@O!%8e$2[AS7{!%8e/!%8[&2\jS7|!%8[92^ZS7}O2S7~O3Q!%3lA7|!%3l02|Q2}Q!%1J1!so$!%-p'!%+<A7|!%+<039Q3:Q!%%r+!%#J$3@Q!$|rA7|!$|r03FQ3GQ!$zP%3IQ!$wt$3NQ!$ukA7|!$uk03TQ3UQ!$sI%3WQ!$qJ$3`Q!$oP$!$oA;7|!$oA03dQ3eQ!$lk%3gQ!$jT$3mQ!$hz$!$hk;7|!$hk03sQ3tQ!$f7%3vQ!$dY$3}Q!$c=$!$c'>7|!$c'341Q42Q!$`:%44Q46Q49Q4>Q!$\~%4AQ4HQ4IQ4MQ!$W|~!$W|%7}g02`QS80Q4QQ7|!$W^,5|O1Q!$W?0Q4UfeQ7}Q80fW!$Be'Q!$Vs$7}Q2hQ80!$Vs+!#A<0!$K/&KO2S81O1S8!$,B&4:Q8!~n$S83!$K/+TO2S84O1S85!sN-!#Q=$86Q!$LT-U!s;%7O1S88!sS-7!s>%9!#BL4!#VS$!#BQ+!$53@Q!$Jw/!#=R';!s27;Q17!#=]/8:!s51;!$J|'!#Bt:!u8&8;O2f!$Hw$!#U,A!sW&7}O2e!#?u+7}!$Gp%8!#yH$!$Gp%Q5GQ80!x+,!$Gf$5IQ80!$G>/Q5JQ5ZQ20Q!$AR05\Q!$<|R82Q83Q85Q86Q88Q89Q!$6ZX!sn6!#cu-!#co-DQ!$3D%S8<!v=&6HO2Q!$4A'6R!$3$18=Q6x!tL$!#ey^!#x@3!u&6!#tAW!urM8<Q8=Q!#h=v!tRT!#azl!tI5!#^&S!#[f+Q7TeS8>g02bF!#ZZ1!t66!#V>B7YeS8?O2Q!#UV3!ss6!#RiAS8@!shC!#Q1AS8A!shC!#NtAS8BQ!#M3/7sQ7}!#LX/7}!#LX+80!#LX%!#Kv,!#Kd>!#9[%!#Kd-7vQ7wQ7xO7!#hj$b!s+-!#HK%!#HE$!#H?H!#H8H!#H1H!#H'H!#G}n!#GvU7{!#Gv'7yQ!#FA/l4path!s4$l!#F@4dGS8C!#F@8f0S8D!#F@:g_S8EO2S8F!#F@D8D!#F@E!so$!#F@J8D!#F@h8D!#F@h8D!#F@h8D!#F@h8D!#F@k8D!#F@~!#F@f8Eg02iUS8GQ4QQ8D!#F@-P!#F@98EQ8G!#F@48EQ2hQ8G!#F@9!#6H4!#E,o!$hl-;Q!#Dd2H!#DdKH!#DdQ8E!#Dd/8E!#Dd&G!#Dd3G!#Dd6G!#Dd08>g02kIfQQ!#;Z+8@Q8AQ!#9M58E!#9M/8E!#9M,G!#9MP!xh&!#9M~!#9M~!#9M~!#9MZ8C!#9M9!#9E-Eg02mIS8IfBfYfXf@Q3<O6Q5EQ1[ff!su,fQ8IO2fBQ!&IyPOFS8J!#[8%!%li]fFOOfEQ1jfDQ1lfC!#[8,8KO7f0O!$?=$C!uG%o2S8L!uG0f2g030[S8M!#;V+Z!#;V&32GS8NO2S8O!%%r'2pQ1J!%3N,!#QB%P!#g9F7r!~[/!~e/QO3Q1[Q1{!#<[,{Q1`fg!{l&MQ1afg!{e$!%AL,g!#fo'CO4!wW$!&9D$!&BVZ!#fE<Q2]!#=o,\Q!v012fQ!ux$!u>%TQ19!%92$!%3%0]O2S8!$^L%8RQ!&X^$f6!%a$\!xx/Q8Ng034:S8SQ2iQ4Pg035kQ8!%1;08T!vi$!%14&5{!wG%fF!zX$2fBQ4UfHQ8NQ8Sf:!#9?3NQ2hQ8S!#9?,!#8yu!#Vw-;!tt$!$zl68U!#90KU!#90+!s9'N!#8j0N!#8j&!%=/$8V!#8m/S!#8m6S!#VS31U!x_,8Q!xU&Q!y/$O2S8W!|O-!x}$^O2!yL,S8XO2Q20Q5JQ8WQ8X!vxE!$knV!w7-8QO2S8Y!$8jG8YQ64Q!$2c$7JQ1=!#|x'!wD>8W!w<'!&HH$?O4Q!$-:$!$?-$!u|%hO2S8Z!$?8$8[Q5UO2Q5RfHfFQ8ZQ1IQ8[Q5WO2!$-7%^!s-&]!s-&\!s-&[!s-&Z!s-&YQ!$-W18TO9eg037XQ7[f?Q7]Q7^f0Q32fGf?!#}j&Q7`Q7af0fGf>!#x]&Q7dQ7e!sQ%=!s;+5J!#w]%HQ7hQ7lO4S8\!s9,!#wp,EO!#wp08]Q7oQ8\Q8]f;O3Q7p!s3,O4f:f9!#?/,N!#?/+8V!#>r&i2m2R!tW%mi2n2HupB012n!#;RH!#:[0LO2fBQ8JQ8K!#;N'Q1Eg039US8^!#;DD^!sg/!#9g13;>S8_!sjE_!sj9i2o1dn0112o01071112k1112l!s'$01!s$%f:O1i2p2F!#Z4$pi2q2BR!s2$qQ1[fc!t9,cfbO2f?Q1rfc!#6e'ZfY!#<I7Bf>f=f@f?!&'+'!#=9YfEfDfCOOfBQ1jfAQ1lf@!#=?+O7ei2r2Rq!u$$ri2s3FRM!uw$si2t2M!%7y$ti2u3SSP!s3$ui2v3QH!s@%vi2w3GLO!s3$wi2x2!s2&xi2y2ST!s2$y!vp'z3Ha!#:x$zi2{2S!#ve${i2|3FL!$/Q$|i2}3FWE!s3$}i2~6canar!si%~i302lopB0130i312st!s2$!#v-$Ii322fc!s8$2i331!t,$33i342t6!s2$4i352t5!s2$5i362t4!s2$6i372t3!s2$7i383s1!sz$38i393s1!u'$39i3:2s9!s2$:i3;2s8!s2$;i3<2s7!s2$<i3=2s!t<%=i3>2s!t<%>i3?2s!t<%?i3@2s!t<%@i3A2s!z2$3Ai3B2a!sn%Bi3C2a!sn%Ci3D2a!sn%Di3E2a!sn%Ei3F2a!sn%Fi3G2a!sn%Gi3H2!#y;$3Hi3I2!w;%3Ii3J2s!s>%Ji3K2s!s>%Ki3L2t!sb%Li3M2t!sJ%Mi3N2t!sJ%Ni3O2tp!s2$Oi3P2g!s2%Pi3Q2s!s2%Qi3R2ra!s2$RpB012og03<gf0O1ei3S2S!wu%So").
Qed.
