(* reloc-zl14c *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Stdio Driver.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import F_memset F_memcpy Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import F_printf_iface F_printf_core F_vfprintf.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import Printf_pieces Printf_fmts.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import F_vfprintf_stdout.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import Printf_bridge.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg Stdio_kit2.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fprintf () := KReplay.lz_vm "#$j3I99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec6Driver8diag_msg00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z00C:!wPyUnpW5Plain>F_printf_ifaceCfwritex_stderr_stmt!tS~!tS9Fstdio_!tX$_flush!tV~!tV><!u{&wfile!x925Logic2eq00C!{#@7Z_to_bv!{&>Z02!uR~!uR99!}7$args!u5A;bv_unsignedC!~vy3Lib5Frame3stk!v$~!v$&4PImg5psegsC56Stdlib6ZArith6BinInt1Z2le!sB<3sub!wv~!wv9=FPRINTF_DEPTH!tM~!tM&:StdioFiles;GLOBALS_TOP!vO>t!vO=pow!u$~!u$59ssp_cells!zq~3Mem7mem_inv!t5~2FP4frm!#3lAD!}]-_in_rang!#4a83and!#<@?Z01!t:A:bv_modulus!#:~;4list00C!#?0}5Monad5implM!tV=prod!#<T-!sF3uni!tv}6Common=P!~#%pieces5outsk!#3G~!#3G7:OUT!#=l%!tJ~!tJ&!uh'bridge<FLUSH!tK&K!wqA1K!yiA1I!#C&9?!s<2>Riscv!sE+=machine_state!#B8~!#B8&9F_f!wG%Dv!s/&!#B4&postC!u^;3sn!#<X~6MState2MS!#=e~!#=e$mkRK!#G$B2!}2~mon8PropExec7seg_rom!ul~5ITree?impl_epost_monoI!t?~Nodes4node!#4r{!t6,7at_node!#7{~!#7{%mbi!{k|!t6%Stdio=!}F'ieces!t>~!t>&;!#LG,!#8O~!#8O7A!#43&diag_postK!#;\@1!#4Q<fst!#9;~!#9;6!wr'!s4%!}|~!}|%9!}|$!}v$:!t9~Tree3Exc3exc!}y~!t9'5epost!#DF74Tru!#;^~!#;^'!#>Z1!w-$tforall!tK~!tK8Boutsk!#Va%leavesK!x\~!x\1!#@x2!wM/1!tU~!tU22!#A@~!#A@2?vf_to!#40+!#6q~!#6q$>!#3=%!tO&!uc~!uc4!#6o'gen_proo!tL~!tL5@!tL/stm!w2~!#fT'6s!xI$K!t8~!t8&!#gf+1!yZ~!yZ&<!#>^$_usa!#9p{!#F,%;!#4N%fmts;A_FMT!tD%!#b\9x!#9&~b3Mem8bytes_a!#Kv=app!v3~mon<F_fmt_fp_lib2zb!#P1A2!vK,5Lists7ListDef6Forall00!#]@;6modulo!#]`<opp!sC=ad!#F2~c6Prelim7zlength!w:~mon5FmtFp7INT_MAX!z=9or!z=~!z=%>!z='_bound!x#=of_n!zc>6!vR&!#7#~PlainD!#HC'core_c!vk$9zb_!tO%!#\w;3nat00C!w-76eq_ind!sB23Nat!z0$4!v1&!{R%4List:!t;%_!}P~!}P%!#4]-9!#4[+!~l~on<!tB&model4parg00K!t@~!t@81!#iF~!#iF-_kit2<fmt_!{p'!#De72eq!#yd=4bool!#fs-!sF81!#KE~Image:ro!u=&b!zu+9micromega;ZifyClasses7rew_iff!sMB5mkrel!|D87iff_sym!#3924Znat5Nat2Z7inj_iffK!}K@2!tRB9and_morph!sOB!}~$ff!t|88iff_refl!sjCmkapp!taC3inj!sI68ZifyInst7Inj_Z_Z!v|Ea!#;6,5!v^$8PeanoNa!#4/+!w#B!sIA8inj_succ!sJ>9is_nonnegI!u#5:ZM!u2,!s`$!zx$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01K!t8L!sQ77EnvRing5PExpr!stF3Op203!u&<8B!t<&C!wS@CZ!sT$Checker_sound!sXA=!sX0C!wg<4find!#5B;:comparison!#5H=!sL/2!sLH3!#A:75False!#=O99!sC$_ind!#O_~!#O_2>!#YB$!#xQ$!#6g,!#>^,7!sI%b!#Ae;4andb!#Fg<le!sC?tb!#:A73and!#XC92ex!zV8!}H,2!}HF8!sJF5!|/E!t9G3!|SI5!vD<>pow_po!#5-&!sN<:pow!sJ'!tA59SatDivModCZ_mod!sP&!s{C7div_mod!zs83no!$'P=mul!sC=div!sC<=mod!ug$!#I>@!sM$neg!sM25!ue$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!#@k|9LiaTuning9zify_done!{4@3!yyF6!zhE!sm7!#;U:2!zpD5Psatz!tF8!sO82!#Am@1!tkN!#:UE4!sIE7!#pa~!#pa77args_ok!#M{~!$+m2Cp!s4/!#]&~!{B$4Step8rw!$5e%!#Ld~!#Ld$F_syscalls7got_ssp!#|/~Cells4cell!#PS{!t631!vc~!vc59ssp_guar!#8<85proj1!sA=2!#fJ~!#fJ32!#fJ~!#fJ$B!|F&cannot_open!#Xq~!#Xq0A!#fP$!tJ~!tJ=?!tH~!tH5!#4b0I!#4b0!tT-!yu~!yu53!yu~!yu&A!uY&read_error!xP~!xP2@!yt%!tI~!tI<>!tG~!tG4!yr1H!yr1!tS,!yq~!yq54!t<~!t<55!{/~!{/&>!vn&too_big!ya~!ya2=!{+%!tF~!tF9;!tD-!#gu~!#gu73!|@~!|@4E!|@1!uj~!{#<6!t<~!t<57!$;r~!$;rEstmt".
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
            F (Z_to_bv 64 0x1b7f0) fc None m (seg_rom psegs)).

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
            F (Z_to_bv 64 0x1b100) fc None m (seg_rom psegs)).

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
  ltac2:(KReplay.run1z_chk (kr_t_F_fprintf ()) [] "#&s_p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3p200g0000S10g001^S11g002AS12g002_S13Q!s%1g003DS14O1O1S15O1S16!s2%7O1S18O1S19O1S1:Q!s%|g003iQ!tq$4US1;!th$!t`&<O1Q1:O2Q11Q12Q!td%=!s;$g005:!s>'6O1S1>O1S1?O1pB1000fSg005\S1@!sS%6:g008?g00:Gf5O1g00<ES1AQ1:fNg00<_S1BQ19g00=ES1C!vH1;!s%'!s82!s/%!vR$!s$=S1DO2O3g00=cS1EfYf7fNfMf5g00?^S1FQ19fWO2O6g00@Hg00AmS1Gf8f6Q!sC%XO2O4g00CZS1Hf7g00D6S1I!sD&YO2S1Jg00DSO2O2Q1Hg00FRS1Kf8O2g00HKS1L!sS&[!s8%gS1MQ!u\&!w3&N!s6$!u`+<O1S1OO1S1PO1S1QO1S1RO2S1S!sh$IDf<f9!s1$K;Q1Gf=!s2$Lbf?!v{$NES1TQ19f_!s>$O8S1U!th%OSS1V!t\&_O2S1WO2Q1LQ1Wg00P1Q!z0%XO2!s_$PZS1YQ1YQ1@!tu%Zg00Q:S1[g00RbS1\!sC'fdO2S1]Q1Gg00SBS1^g00SbS1_Q1]g00UTS1`fdO1Q1^f0g00WPS1afdO1O5g00YMS1b!sr,g00YmS1c!s5%@O4Q1^Q!t;-eO2S1dg00ZMS1eg00[TS1ffgfefdfcfbf^f]fTfSfRfQfPfO!x`$LfKfFfBfAfDg00]US1g!sw+gf1O3f0OGi203ms'pB0120i212bs!s2$1pB00!~A$^2S1hg00_WS1ifbfaf`f_!t?$\f[fZfYfXfWfVfU!tO8JfIfHfGfFfEfDOOfCQ!{_$Q!{Z3!{f2!{`84!{`A!s$$2S1jfBg00a<S1kQ1:O1S1lfAg00a^S1mQ1GO1O7O7S1ng00cMg00e>S1o!x8%ffS1p!sJ$!wE$^!w@%qg00hOfe!v]'Q!x\$j7feQ!wz'1O3!sD'g00kgffQ1Nf0!sF'O4i223buf!v{$2fAO6Q1qQ!x:$mUS1r!x:MfCg00oXS1sQ1gQ1^!x:+I!x3'31p!s1$3!t1$rff!t#&a!wz$!wj7EfAf@fCfBg0108S1tQ1^fff0O3!t2&!s2$OH!s}'hQ1i!sy&!x{ZOOfDQ1jfCQ1lfBQ!w_+S1ug010UQ1Gfef1!v~+AfeQ1eQ!vGQQ1sf1!v8/42!{Q&4Q!t6$2SQ!xh$Q!xc&g014>S1v!xk%Q1!~C$wO1S1xQ1_Q1dQ1`fe!~3%1Q1a!s2%!~#,!x~,AO4O6S1yQ1x!u-$Ug015iS1z!t%'!~;,gO2S1{O2S1|Q1|!sT$ffifgff!u`$`f_!vo8HfDfCfFQ!~4-i!wt%!t'/iO2S1}f1O3!~N%!v$%!x6%S1~!v=$4Q1vQ1|p-0f1g017PS20Q1Afh!t&/h!t&5hO2S21!y0$3fDO3i251ri261qn10112500020010126O2!tH-5Q1zQ1w!s%$!xBV!te/g!te'{!uZ%S22!x_,!u]%O2!x[%7l!xX$o!x['!wa$xQ!x\,!uP,fO2O2S23p-0f0Q!v+%g!tE:!uu%CO3!uk5!uc'y!uf1!#7_MQ!uE$G!uE79i!|/1O4f0O:!uH&23!z4%Q!z/+21O2S24Q24!tR&jfh!yz&af`!}k8IfEfDfG!un/j!xt5jO2S25!wD'6!y{427!y{,24!y{$!vp&i!zz8}!vp&E!vp7O2!uH,1}O2S28Q28!y\&kfi!uJ&bfa!#477JfFfEfHfG!y\2k!uM5kO2S29!|G+!yh0S2:f2f1O4!#D+$pB1120f0!w9-|Q1~g01;lS2;Q1|O!ux%20O2!sH&24Q27Q2;Q24O1f1!sC$!s>$8Q2:!s>$8O1f2O4f0!x2-5O2S2<Q2<!x2&lfj!uj&cfb!#6{7KfGfFfI!uc/l!uc5lO2S2=!#3+92>!t^$<O1f3!tv$g01=WS2?!tg-=O2S2@Q2@!wQ&nflfk!tk$efd!#8h7MfIfHfKfJ!wQ2n!tl5nO2S2A!wQ9!ti$@O1f5O4ei272H!#3o$7i282H1!s2$8!z?$2n210100!y`%!s/$00i292H!sq%9!s}%!x&$!|@&!x?,2<Q2>g01>3S2BQ2<f1O2!{;%AfjQ26fFO3!zZ/29O2S2CQ2C!v/&m!v,&h!~V$!#;o6LfHfGfJfI!v/2m!v/5mO2S2D!v/;BQ2Cf2O!z_8^!wt%!~{4AO2S2EQ2E!yo&pfnfm!x2$gff!#=t7OfKfJfM!tx/p!tx5p!tU$!yl8F!tx$EQ1b!tP%!|`%S2G!vx,n!y/72AQ2G!sy$J!w:1!tE-oO2S2HO2S2IQ2I!wI&qfo!uL&hfg!#@B7PfLfKfNfM!wI2q!uO5qO2S2J!~};K!uR$I!uR'Hf3f2O4!wY5!s+$3f0Q29!}E0!z7-EQ!vH4Q1s!vI%L!vIFL!vI12IQ!tl4Q1s!tm9f0!vp,!yI4JO2S2MQ2M!yI&sfqfp!w%$jfi!#DE7RfNfMfP!tx/s!vx5sO2S2N!yL9!u/$M!u/'!#3A$!#B\+q!yY%O4S2O!v8,q!x872JQ2O!t0$M!v8%U!y^8rO2S2PO2S2QQ2Q!u_&tfr!ua&kfj!#G$7SfOfNfQ!tG/t!u_5tO2S2R!u_>Q!u_'P!u_2r!yf&4S2S!w|%Q1Afr!t>/r!u_'PQ2S!t0$NO3!x+-NO2S2TQ2T!|'&ufs!uM&lfk!#IO7TfPfOfRfQ!|'2u!uP5uO2S2U!#4N=T!uP'N!uP2sf4f3O4!zK$!#;C2RO2S2VQ2V!wN&vft!u'&mfl!#KT7UfQfPfS!t|/v!t|5vO2S2W!wN>V!t|'R!t|2tf5f4!t|&3!wK%u!v972U!sh'U!sh2uf6f5!sh$3O3fQO3g01?^!uQMfRf6f5f1f0OJ!vI-WO2S2XQ2X!xL&xfvfu!sz$ofn!#ER'!sz/W!sr$UfT!xL2x!vN5x!#7z,!xI5X!ua'W!ua2vf7f6!vK&5O4e!sZ$7!s+$!#=7=!sF$9!t4-4i2:1b!s1$:!s]%i2;1li2<1sn2001123!sg%12;12<!ti%i2=1un0112=01010!#>W$=!tF'!s]1=!sW$>1a!sK$>f0O1i2?1e!#Ee$?0102011112>!sG$5O:O8Q1q!wC%ff!w:&h!#N~%c!w&$!#Ro6GfCfBfEfD!w:'^fh!#Tz&Q1r!#OjLfEQ!#Ta$if2!#Ta'!s2$f1OI!#>B6fj!tt&!#DpKfH!tt,l!xR%fl!#6o%!u$+!#@tO!u$$m!sq&m!#5%$S2Y!u7+mQ2Y!u85!s+$<f0fi!u8&!#IlU^fk!tE&k!#<:%!u9%f0i2@2H!#Uy$@!z3/!yQ-0!yQB!z0%>O:Q1[feQ1GQ1^g01AZfef1O2fAQ1rfe!}7+\f[!#Xv7Df@f?fBfAOFQ1uO7S2Zei2A1!#Yz$Ai2B2p!#`9$BQ1ZQ1nQ2Z!vF-Bg01CKfdf=f<O3g01EI!#bl$0Q1Ef0fC!wd$A!#dH%cO2S2[O6Q1[fg!u%+GFS2\fg!u+$C!#TUQOF!#[l%!#3s6!#[pKOOfFQ1jfEQ1lfD!#[l,2]O7i2C2DA!ud$Cfd!#3n&Q1Eg01I0S2^f0O1fD!t<$B!u_&dO2S2_O6f4g01J^S2`f1O1Q1UQ!#kc$\!#b}$g01LMS2aO2S2b!v]$NCS2c!t2$?O1S2dQ2d!#Zs$N]S2eQ1GfF!t1&\O2S2fg01PES2gQ1?g01PbS2hf2O1g01RPS2iQ1?!t8$>Q1VO2S2jf0O3S2kO3O4!s~%S0S2lQ1@!s%$UQ1LQ1Vf0O2Q1Lf0!#dm,8O1O1S2mO1S2nO2O2i2D1c!y/$DS2o!~o%!#j'$1SQS2pg01T1S2qg01TNS2rQ2rQ!t~$TkS2sQ1@f2O2S2tO2!t4$4O1O2S2uO1!s5$6O1S2vO2Q2sQ1?f0O2S2w!#Aw%LQ2tQ1Ig01VVQ2nO2S2x!sA$g01XBS2yQ1H!t<$uQ2wO2fDO2Q1H!vU&fO2S2zQ2f!#ml$U!s@$K!s6$!s]$uQ1SO2!s$/i2E5slack!uc$EO2S2{Q1[Q1}!{$%Q1_!s2$`fiO1Q1^Q2`f2O1Q1afiO1O5!#:;-i!#Y>'EO4S2|!sU$5!#?O%!#SlX!#7p%!#?5-!#js%S2}!|'&!#8-&!|/XOOfHQ1jfGQ1lfF!|'/~O7f0!{8&^Q2bO3Q2cQ!zs'Q!zn%IQ1WQ!z_$Q2hf5O1Q!z=+Q!z8%2of5!yT'Q2pQ2q!x+$r!s_$!y@$5O2S30!y@031O1Q!y8%!y-,30Q!xy&Q!xt+31!xt%G!xt/iO2S32Q1W!xt1!#ql$HQ31!xt4!xk+3!u[7J!s~&`O2S34!ue,6!ue96!ue834!ue&6O2S35!ue16!ue75!ue66!ue%H!ue/jO2S37Q34!ue134!ue&6!ue:S38Q1[Q2D!{P,2DQ1`fm!{P+6!{P%m!{P3m!{P+IO4S39!sU$A!#UM_!{P>3:!{P&!#>V&!{XXOOfLQ1jfKQ1lfJ!{P-3;!{P$!x`/!#yq&bO2S3<!x`,8!x`98!x`9<!x`&8O2S3=!x`1>!x`7=!x`6>!x`%J!x`/lO2Q3<!x]2<!x]&>!x]4S3?!uQ,MQ2[!uG,9O1Q!#9?$2j!#H^$O4S3@!uT09!uT82[!uT&9O2S3A!uT1B!uT+sQ1?f!s:$C!u^,A!u^6BQ3CO2fK!u^/mO2S3DQ2[!ua12[!ua&B!ua2S3E!{8$J!{8-JQ1`fq!{8+:!{8%q!{83q!{8+MO4S3FQ!#S9%!#T[]!{8?G!{8&!#\;&!{@XOOfPQ1jfOQ1lfN!{8/H!{8%!x_$O!vk&eO2!xf,;!xf/3!xf'I!xf0<!xf9z!xf&<O2S3J!xf1K!xf14O2S3L!xf,J!xf6KQ3LO2fN!xf/pO2Q2z!xc2z!xc&K!xc4M!u,0=O3S3N!u06!t&%gO2S3O!u:&=O2S3P!u:1Q!u:15O2S3R!u:,P!u:6QQ3RO2fO!u:/qO2Q3O!u:13!sH&3Q!u:0S3S!zu$U!zu-UQ1`fu!zu+>!zu%u!zu3u!zu+QO4S3T!#S;&!zu$!#T_K!#TZ/!zu?U!zu&!#[,&!z}XOOfTQ1jfSQ1lfR!zu/V!zu%!x8'?O3S3W!x8637!x-&@O2S3X!x-1Y!x-18O2S3Z!x-,X!x-6YQ3ZO2fR!x-/tO2Q37!x-27!x-&Y!x-2[!z,<kO2S3\!t}&AO2S3]!t}1^!t}19O2S3_O2S3`!u$']!u$6^Q3_O2fS!u$/uO2S3aQ3\!u'2\!u'&^!u'-S3bQ1[!#Z/-yO2S3c!z@,3cQ1`fy!z@+B!z@%y!z@3y!z@+UO4S3dQ!#[-0!}l$!zL$|fzfyfxfw!yT$!yD7[!y6$Y!zL/|!zL?e!zL&w!{N+!zTVOOfXQ1jfWQ1lfV!zL/f!#G#$!z92D!x:&C!w+%!x7'!x41;!w&%g!x1&!sX%DO2S3h!x;5!yE/nO2S3iQ3h!y;1j!s~&<O2O2fV!xd/xO2Q3i!xa2i!xa&j!xa0k!t]0EO2S3l!t]$S3m!t`<oO2S3nQ3l!t`1o!t`&=!t`$W!t`/!y`$pQ3n!tc2n!tc&o!tc+S3q!zD2}O2S3r!zD-rQ1`f}!zD+F!zD%}!zD3}!zD+YO4S3s!zD2~!zD'p+01Af~f}f|f{!yO$!y?7_!y1$]!zG-!s^%!zJ>t!zJ&{!{L+!zRVOOf\Q1jf[Q1lfZ!zJ/u!zJ%!x&'GO2!x#&v!x#<rO2S3w!sW&H!zl1S3x!x-&@!x-$Z!x-/|O2S3yQ3w!x-2w!x-&x!x--z!tM<sO2S3{!tM&I!tM3|!tM&A!tM$[!tM/}O2Q3{!t,%}!tM-{!tM&|!tM&S3~!yS1p+01BO2S40!yV,40Q1`!s?%!yY'J!yY$!s:&!y\0!s:$!y_+]O4S41!y_1p+01C!yb/E!s8$!s_$!y9$p+01@!xs$!xc7!#fD$a!yn2E!yn>42!yn%!s~%!zv'!yyVOOf`Q1jf_Q1lf^!yq-43!#<c$!x213a!x$&K!x$1!w}&C!w}$]!w}-!to$O2Q3a!wb$44!x$,!xE%vO2S45!sX%!t2%45!t2&L!t22!xN&46g01X\Q1Gfa!sk&wO2S47!#FE+M!#FE-EO3O3S48fAO5S49!tO'VQ47!tE+47g01ZJS4:g01ZjS4;Q1?Q48O2!tH%MQ!$J3%8O1S4<O2S4=!t[%>g01[JS4?fNO1Q1Ag01]KS4@Q!si%2hfN!si$4;Q1@fNO2O3S4!sL$jS4BQ!sO,!u2'O!u2/GO3S4CO3O2Q4@!u0,!ul%zO2S4DO2S4E!u='DQ4:f0!t?%!to$i2F1n!yQ$Ff1g01^FS4F!tj,O!tj+?Q4!x+$S4Gg01^]!t\-!tO$6S4H!tO,3p!vY+3pQ4:Q4G!tC-S4IQ!uR0hfP!sE%!u:4{O2S4J!wN,J!ss$Ff0!sa'!v$'IO3S4!z4$!t7-!uO&!sS%@fPO2S4Lf1O6S4MQ1UQ!v71Q4FQ4L!t#3HO3!s|2S4NfSp+01Gp+01F!~-+D!~38!}3XQ2ag01_<S4OQ2ig01a0S4Pg01bbfQO1Q1cQ4PO1O3S4QQ2`!s:$2r!z@$!$K>'4O1O1S4RO1S4SO1!|C&QO2S4TO2!#jh%Mf_g01dTS4UfeQ2aQ4OfWg01fNS4Vg01fhS4Wg01gHS4XO2S4YQ1AQ!s9%hS4ZQ1GQ2aQ2hQ4OO1O3Q4XO3dg01iTS4[!sR$!xT-QO1O2S4\!wV&!tZ$]O3Q1AQ1@!wH$\O1S4^!s1$]O1S4_O3S4`g01j;S4a!y7$@!s|%O1Q4:!s`%O1!t4$@g01j`!ss+f1!sI$!{U$!t1$4@f1f0O3g01k!#pQ%O3i2G1y!y>$Gi2H1x!s1$HQ4\Q4^Q4V!sq$^O2Q4]Q4_!s7'_O2O<f2O4S4bQ4`Q4[!{a-yO2S4c!{d'y!yo'!uh$RO2S4dg01k`S4e!v7%fJO2S4fO1S4gO2S4hO1S4iO2S4j!z/$S4k!#<>$!s{/2r!s~$dO1S4l!s4'!sj$m!#E3,2!zr-ng01l?Q4cQ4k!sq01@f!#93$!{p%!#M\$r!#lV%!sn$!sD%S4oQ4mO1S4pO2S4qO1S4rO2S4s!t2$g01lh!t,$cQ4Vp-0Q4cO2Q1A!s1%Q4cO3eO3Q4a!#mo&H!tI/!s4$Q1@g01mNQ1H!wf&!#{r$G!w\'jQ4sg01mlS4t!sm'!s%-2r!sy0!s18!sJ$!x4$V!t=%nR!tH+o5Q2r!tH&4O2i2I1m!s]$!$#Q$FQ3y!x@$!xt$3yO2Q4iQ4rg01oYS4u!z]'!t,%:!z^$!tR84!tL&!#74'!s>'hQ4qQ4t!{5%!su/g020>!sz&4:Q2rg020^Q4dQ4l!sr'lO2Q4gQ4pQ!tY%!se+4e!s`'og021AQ4fQ4m!s]'mO2O<OBO<OBQ4=!s%$!s?%=!x,$!s1%Q4=O3eO<O6f1O4S4vQ4ng021eS4w!~>,S!~>%xO1S4y!#<4&:Q4x!s>%zQ!sS'fLO2S4{O1S4|!sN-{!sN%}!sN'@fUO2S4~O1S50!sN-~!sN$51Q1cg022JS52O1Q1YQ52O1g0236S53!~w$g023TS54!s3'42S55g024VS56!s;'5AS57Q1^Q1^g025`S58g026@S59!wA%6kS5:!vk$VO2S5;g027NS5<Q!s<&C!$c~0!s+2;!#v#&5=!$[;4S5>O2O4Q1sO7g0285Q!tf&Q58O2S5?g028Wf0f2Q!#6z+29If0f!~<$!#6m$2:5!tm%f1O3O4S5@i2J4__ffpB212Ji2K8__varmap!s8$Ki2L5__wit!s5$L!v{&5>O2f0i2M7__arith!sD$Mi2N5cstr1!s5$Ni2O!s5$0!s5$Oi2P4cstr!s4$Pi2Q3AB!sA%Qi2R4LZS!s4%R!t3&2aO2eQ1Ag02:TS5Ag02;:S5Bg02;`S5CO3Q4BQ5AQ5!s+%Ap-0f0g02<FS5DQ20Q5Dn0112D0003!$0y,?Q2?Q5Cf0O6Q5Dg02<cS5EQ5Df0O2!tQ$A!#4y%5F!#5V%2!#F/%Q4O!#6+'d!wP$=BS5GQ4O!w=/?=S5!#4V'2?Yg02@7!#{b%g02@Tf0Q!#{O$!t6$DS5IQ4O!#;\&O2Q4Yg02A1S5J!#s65fQ3y!#Cn+R!#mJ8R!#mJ8y!#=u%R!#G:0S5K!#mG5!#:D%!#NB/5K!sH$S5Lfd!#Hn1GO2S5M!sY$!s[/5LQ1D!#Bx'1D!#?d&!$d&&4S!{L/NO2S5O!sk8IQ1IQ5M!sf13Q1<!s`%P!s,%QO1S5RO2S5S!sP43Q1O!t;/TO1S5UO2S5V!to+5VQ5RO2!tP:!s{6P!sx/WO2S5X!ss,X!vs%!ss'HQ5!#h-2!s$%!xv$ES5YO2S5ZQ20g02ALS5[Q2dQ5YfIQ5J!xm&eQ4J!xm,QO1Q4K!~'%\!xp0QO3S5]!xs64JQ4_!xl1!#a\'4:!#6w%IO2O1S5_O2S5`!x~,4JO2S5a!y%1^Q!sN%bfc!y%2FO2S5c!s\&dO2S5e!vp-b!y/+5O!sJ&fO2S5g!sJ1!xf%c!w]$S5hQ!wx%i!w',i!wx%!sh%jO2S5k!sh35hQ!wb%l!s],l!ui&!s]$mO2S5n!sW$!#cO$S5oO2S5pO2S5qO2S5rO2S5sO2S5tO2S5uO2S5vfEQ5JQ5]Q5ufA!s1$`Q5tf=!s1$aQ5sQ!#D$%vQ4nQ4yQ4zQ4|Q4}Q50Q51p-0Q1@Q1cQ!#:81AfS5wQ1@f!we$xQ!#:8+BDS5y!#8K+!#:-%Q58g02BhS5z!sB7Q55!s=99Q1@!#:<,3!s%L!#:T'5O1S5{O1S5|O1!s$AS5}O2Q5<g02CLS5~!tD$4O2S60!#:x%S61g02CoS62!t~7f3O6O7S63Q1kQ1^O1!uNB;g02DSS64Q!t0+O8Q5?Q5@!#;6$!#;&$!#:y$i2S4__x!#Dx$Si2T4__p!s4%T!wn'!|Z$5}f0O2S65!wc$66!$4f%1O2!$::,S!s+$T!#f`%!#]O+p!#\4%67!|z'@fW!|z$68!}J069!zE%6:Q67f:O3!#<Q$!#<H$!#<?$!#<7$!#<0$!#<$$S6;!z8$eQ5r!z8Ag02E:S6<Q1NQ1RO2S6=!~A&1NO2S6>Q!#Se%RO2!s?'S!uX-000S6?!sK'!sY$@!#4e$EbS6A!s}%f1O3!#\X$i2U2H!$EB$US6BQ!sS$!sd'!s~/!sF$Cg02FFS6D!#oU1p!#^^%!vX+X!#YO&!#jF+S6E!~6$S6F!t-&6E!#4D%V!s?&G!s4'p!t-6E!t-/Z!t-7H!sm$!v&3IQ!vk%4<O2S6JQ!v`+4<!v`+4=!s\3K!v$&!vP%4<!vP,!vJ'L!vJ0!sh0!sF$Mg02G7!u?,5c!u5,[!u55!uy&Ng02GX!#I,%2vQ1VO3S6OO1!s9'!su+M!su,\!v+7P!#K'$H1Q2vg02HNS6QQ6P!vB&Q2p!s3'S6RO2O3!up'Sg02Hk!sC,T!vB&2vO!#g<'!wi:H!wi/]!tc7U!s{&V!wA%6V!wy0S6Wg02IRQ!sN+XQ1L!u}&!#A3&2v!tK9I!tK/^!tK7Y!s{&!#il%6Z!s}$!tK,[g02J9Q!sN+\Q6O!w=&6Q!t@6J!t@/_!t@7]!vT&V!v},^g02J_Q!sA&S6_!t3,!uM8K!t3/`!t37`!t3%6`!t3,aQ2?g02KEQ!sD&S6beS6cQ6bQ1!#S|1!#;%3M4S6d!uk$!s+$!#;5$4O2f2Q!#NS%O4S6ef1!sG05O2S6ff3!sJ,O4!#;d&Q!#;_;MRS6g!#;_Sg02N6S6h!ts$!s+/0Q!#:[%3!#7T'iO3!#<6,!vS%3S6j!sP';!s;-kQ5<!s>'!uF$l!#:;%!#:mA!sX%<O2Q5<!#:p,7S6m!#;W'6m!#;$<!#:x&V4__x!#EI$Vi2W4__x3!s4$Wi2X4__x4!s4$Xi2Y4__x5!s4$Y!x=1@!#lA1f0f!yH0S6nf2O2f3!{k$f4f0!~m%!s[11f!#KM06of3O2S6pf!$>\$f5f1!#6i/!#<G&V!s+$W!s+$X!s+$Yf0!{4,WO2S6qft!#FN+Z!{'%r!{K,b!s8%s!s\,MO2S6tfFO6!#<Z$!#t$7p+01LO2S6u!sq,a!|>3!tF,Y!sA%S6vfsO!#GC0VO2S6wQ6uO2O2ei2Z2H4!tG$Zi2[2H!#>/$[!s+$7!s+$8!s+$9!s+$AS6xi2\7__sat1!#Ql$\i2]!s7&!sc%]i2^!s7&!t$%^i2_!s7&5!s7$_i2`!s7&!uk%`!s+$!#?G;Q5JQ5gQ5q!#FVC!#FY8Q!#FJ+!}d:Q!#Cd,!}j:!#DK94O6S6y!|RA!}w%!}_&DO2!s1&5NO2O3!|e2!|WC!#DI$i2a4__p!|]%a!uo,66Q2yf3Q1HQ5O!{+:T!s+$a!#DS'69!yO,O!yj'DO2Q!#D3&!x4%!#D3Cz!wm$kQ5p!wmAQ6=Q6?Q6BQ6CQ6FQ6IQ6JQ6KQ6LQ6MQ6NQ6SQ6TQ6WQ6XQ6[Q6\Q6^Q6_Q6aQ!#8572iQ52g02NYg02OES6{!#6F$OnS6|Q!#bB%eQ4eg02PWS6}O1O1S6~!ua$!sS$Q!sN%6~O2Q!sY+!sN$2O3O3g02Q6O2!yn'O3S70!ys+!#9F%!#9&,!#8s$f3Q6fO4O4S71!z=C!#7%E4RO2S7!#L8%QbS73!tE$l!#M_85T!#Lp,74O2S75!#ZM$sO7S76!#L:+!{v:!#:WTQ!#9Y$72!#9NG6l!#9F277!}9C!tLG!v4$!v:25!vY$8O3S79!s9'UO2O3S7:!t{I!}w$7:Q78!}g6!}iHV!#;2$!#;&$!#:z81Hf4Q1If3Q74O2O2S7;!#8[%6pf5!#:q&!~3$S7<!#:t2!#;<%!#8[&f!xb$=!#Wo$f5!uz&>!#Wn$7?O!#W7&7?!sA$f2!#J{2!#;>BftQ6qQ6rQ6sQ6tflfFO7S7!u{%!#:c&6v!#Y?%6w!tO&A!tO&B!tO,B!#Y?$!#:0%!sf$Z!s+$!#9|<7C!s/$\!s+$]!s+$^!s+$_!s+$!#9EFnQ5o!#4V~!#4V6!#3;,!~qE!}ZE!|?o!{~+W!{~%D!{~OD!sc&2v!#:o7!|-k7;Q!{]+!{@%7>!#_G$7E!ye,!#T7$!{6SQ!zx87A!t-&F!t-,F!#KX%!zmOG!s/$!zm[!#`[G!#A'4!#L/-2O2f1!#LP,7H!#:0C!#`a8!#@yCj!#:?$RES7IQ!#A++NO2S7JQ12Q1Q!#</$K!#:''LO!{/,7L!yDNT!us-Uf!#RV$n!#i`%!s3$o!#[,2!xn/!#^e%5}Q67O2Q68!#@|N7MO4!s$1Q1UQ!#j'$!#iv;T!#K=/7N!$GF0IO2S7OO2!si$!#ic07NQ7OO2S7PfcO2Q5dO!#m:,7P!#E'%f!s<25iO2Q5j!s<3lO2Q5m!v@%7N!#m/7S7QeO4Q2?O4g02RhS7RQ1D!#ij$fefcQ5cQ5lQ2iQ1:f{!s-&z!s-&y!s-&x!s-&w!s-&vQ1c!%UM$7SO3!s$,Q4QO9S7Teg02TafQ!#7<A1!#IUV!zrA0Q64!#5_%!#{z5!s%m4RO1!s$[S7U!#JW'2nO2!#CS,V!|L,V!|LC!uT$Lf0Q1IQ7U!$sR$7!%_`$f1Q7W!|<1f0Q68f?O2!{zGQ1LQ4TQ2xO2eS7XO2Q4VQ1YQ1\!s%-@Q1@O2!s'2S7Y!$8E$7Y!|$%Zf\!xtF!xw5!#5,E!xwB!#;X'6iQ!#GX/[!w',[!#4QHS7!uf&Q1H!w7$f1!#C_%Q1Hf1Q1If2!s7&!#4P4S7]f0Q6ufifa!#kLI7^!|Hw61!#?K+1!uoCS7_!vZ$5!#6W$!#n\2S7`f0fif`!ygIS7a!~j~!~j@!#:;+b!xf,b!uuEc!|n,S!|c'!#9y2S7d!xI%_!u}KeQ5Jg02VaS7fQ1Gfeg02XJS7gQ2ig02Z?S7hg02[gS7i!%&E&2]OS7jO2!|g&h!#<c$kO4S7lQ!sm&Q7jQ2iQ7hQ7ifb!sP/O4S7mg02_FS7nQ7lQ7mfXO3g02_aS7o!s8,O4S7pfWfVQ!$-4$1!#wv<2m!#5&4qO1S7rQ2aO2dQ!$-v-!#]|&!$-y$!#]}&3!s%?5QO!#689sO2dOl!$Rw4IO2S7t!$Rw+7t!$Rw%IO!$Rw&QO!$Rw&I!$Rw5I!$Rw'dO4S7u!sn$!t10JO!$Rw,L!s8$!s_$p+01Hp!$H5&!$G~$!$Gh7jfffe!%a#/!sp$!$R}=7v!$R}+!$I;tOOfgQ1jffQ1lfe!$S:,7wO7ei2b2AB!zv$b!s+%i2c3LZS!s3$c!s9'd2G!$4[$di2e2DJ!s2$e!%?R'110!%?R5Ai2f3LEN!s3$f!%84'!sS<g3SLK!s3$g!sSEh2HF!s2$h!sREi2BY!s2$i!u$C!s+$E!sx712H!sx-j3Ha!#~3$j!tM=O2Q1[fh!zm&2\fhQ2^f1O1O2fD!%@fQOFS7x!$`+%!%/O]fHOOfGQ1jfFQ1lfE!x}/yO7!%Dx$Ci2k5argv!ue%kf0!#7U$1@O!%8b$2`<S7z!%8b/!%8X&2ajS7{!%8X92c_S7|O2S7}O3Q!%3iA7{!%3i02|Q2}Q!%1G1!so$!%-m'!%+9A7{!%+9039Q3:Q!%%o+!%#G$3@Q!$|oA7{!$|o03FQ3GQ!$zM%3IQ!$wq$3NQ!$uhA7{!$uh03TQ3UQ!$sF%3WQ!$qG$3`Q!$oM$!$o>;7{!$o>03dQ3eQ!$lh%3gQ!$jQ$3mQ!$hw$!$hh;7{!$hh03sQ3tQ!$f4%3vQ!$dV$3}Q!$c:$!$c$>7{!$c$341Q42Q!$`7%44Q46Q49Q4>Q!$\{%4AQ4HQ4IQ4MQ!$Wy~!$Wy%7|g02e[S7~Q4QQ7{!$W[,5|O1Q!$W<0Q4UfeQ7|Q7~fW!$Bb'Q!$Vp$7|Q2hQ7~!$Vp+!#A<B!#A92!#U=$!#A>+!$3u@Q!$Ia/!#<?';!s27;Q17!#<J/80!s511!$If'!#Aa:Q!$&B$81O2f0!#A6F!sW&7|O2e!#>b+7!$jL$@Q7~O!$FZ,Q5GQ7~!vq,!$FP$5IQ7~!$F$/Q5JQ5ZQ20Q!$@<05\Q!$;fF!$4`K!#a{0!#au-DQ!$1J%S8!$2G&6HO2Q!$2G'6R!$1-183Q6x!v2$!#d#^gQ5qQ!#qcY!u6-82Q83Q!#e_~!#e_9!tR5!#_D`!#Zh5!#XL+Q7TeS84g02gUfQQ7XO2Q7Zf\Q7^Q7aQ7eQ!#F|/7r!ze$d!ze0!#FI'!zh$1O2Q!#Eg,!#EU>!#3L%!#EU-7uQ7vQ7wO7!#bX$b!s+-!#B<%!#B6$!#B0H!#B%H!#AzH!#AtH!#Ann!#AgU7z!#Ag'7xQ!#@2/l4path!s4$l!#@14i[S85!#@18kIS86!#@1:m=S87O2S88!#@1D86!#@1E!so$!#@1J86!#@1h86!#@1h86!#@1h86!#@1h86!#@1k86!#@1~!#@1f87g02o8S89Q4QQ86!#@1-P!#@1987Q89!#@1487Q2hQ89!#@1~!#@1<!$bZ-;Q!#?h2:!#?hK:!#?hQ87!#?h/8!%;w%Q89!#?h289!#?h589!#?h084g0311!#9MH87!#9M/8!$NG+!tM%!#9MM!xh&!#9M~!#9M~!#9M~!#9MZ85!#9M9!#9E-Eg0336S8;fBfYfXf@Q3<O6Q5EQ1[ff!su,fQ8;O2fBQ!&CgPOFS8<!#U%%!%fW]fFOOfEQ1jfDQ1lfC!#U%,8=O7f0O!$9'$C!uG%4dS8>!uG0f2g036RS8?!#;V+Z!#;V&38CS8@O2S8A!${`'2pQ1J!%,<,7O1O2S8B!#a&F7q!~[/!~e/CO3Q1[Q1{!#<[,{Q1`fg!{l&?Q1afg!{e$!%;:,g!#``'CO4!wW$!&32$!&<DZ!#`6<Q2]!#=o,\Q!v012fQ!ux$!u>%TQ19!%2x$!%+o0]O2S8DO2Q1LQ8DQ!&RL$f6!%Zn\!xx/Q8@g03:;S8EQ2iQ4Pg03<1Q8CO!%'%-8F!vi$!%&z&5{!wG%fF!zX$2fBQ4UfHQ8@Q8Ef:!#9?3@Q2hQ8E!#9?,!#8yu!#Q{-;!tt$!$tZ68G!#90KG!#90+!s9'@!#8j0@!#8j&EO2O2S8H!#8m/E!#8m6E!#QW31U!x_,8C!xU&C!y/$O2S8I!|O-!x}$^O2!yL,S8JO2Q20Q5JQ8IQ8J!vxE!$e\V!w7-8CO2S8K!$2XG8KQ64Q!$+Q$7JQ1=!#vi'!wD>8I!w<'!&B6$?O4Q!$$$$!$8t$!u|%hO2S8L!$8~$8MQ5UO2Q5RfHfFQ8LQ1IQ8MQ5WO2!$#}%^!s-&]!s-&\!s-&[!s-&Z!s-&YQ!$$E18FO9eg03=cQ7Zf?Q7\Q7]f0Q32fGf?!#w[&Q7_Q7`f0fGf>!#rN&Q7cQ7d!sQ%=!s;+5J!#qN%HQ7gQ7kO4S8N!s9,!#qa,EO!#qa08OQ7nQ8NQ8Of;O3Q7o!s3,O4f:f9!#?/,@!#?/+8H!#>r&i2m2R!tW%mi2n2HupB012n!#;RH!#:[0>O2fBQ8<Q8=!#;N'!#8{$?eS8P!#;DDP!sg/!#9g2ASS8Q!sjEQ!sj9i2o1dn0112o01071112k1112l!s'$01!s$%f:O1i2p2F!#VX$pi2q2BR!s2$qQ1[fc!t9,cfbO2f?Q1rfc!#6e'ZfY!#<I7Bf>f=f@f?!%|r'!#=9YfEfDfCOOfBQ1jfAQ1lf@!#=?+O7ei2r2Rq!u$$ri2s3FRM!uw$si2t2M!%1g$ti2u3SSP!s3$ui2v3QH!s@%vi2w3GLO!s3$wi2x2!s2&xi2y2ST!s2$y!vp'z3Ha!#:x$zi2{2S!#pV${i2|3FL!$%B$|i2}3FWE!s3$}i2~6canar!si%~i302lopB0130i312st!s2$!#ow$Ii322fc!s8$2i331!t,$33i342t6!s2$4i352t5!s2$5i362t4!s2$6i372t3!s2$7i383s1!sz$38i393s1!u'$39i3:2s9!s2$:i3;2s8!s2$;i3<2s7!s2$<i3=2s!t<%=i3>2s!t<%>i3?2s!t<%?i3@2s!t<%@i3A2s!z2$3Ai3B2a!sn%Bi3C2a!sn%Ci3D2a!sn%Di3E2a!sn%Ei3F2a!sn%Fi3G2a!sn%Gi3H2!#s+$3Hi3I2!w;%3Ii3J2s!s>%Ji3K2s!s>%Ki3L2t!sb%Li3M2t!sJ%Mi3N2t!sJ%Ni3O2tp!s2$Oi3P2g!s2%Pi3Q2s!s2%Qi3R2ra!s2$RpB012og03CAf0O1ei3S2S!wu%So").
Qed.
