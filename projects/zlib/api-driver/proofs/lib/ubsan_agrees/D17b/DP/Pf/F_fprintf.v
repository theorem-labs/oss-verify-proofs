(*                        re-pointed at the r2 diag statement D17b/DP/Pf/F_diag_r2 (                     ). *)
(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [sm, lane P] patched by                  (client needs beyond relocation; see its header). *)
(* [comment removed for export]







 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
(* tablify: table AddrP.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Stdio Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import F_memset F_memcpy Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Pf Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_printf_core F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Pf Require Import F_diag_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_pieces Printf_fmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Pf Require Import F_vfprintf_stdout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Pf Require Import Printf_bridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg Stdio_kit2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_F_fprintf () := KReplay.lz_vm "#$J6I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec6D!sC$8diag_msg00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z00C;!w,VD17b2DP2Pf>F_printf_ifaceCfwritex_stderr_stmt!t0qFstdio_!t5$_flush!t3v<!u5&wfile!w$25Logic2eq00C!yn@7Z_to_bv!yq>Z02!u/b9F_!{N$r2<!s-$args_r2!thA;bv_unsignedC!|uV3Lib5Frame3stkC:!u8]5DPImg5psegsC56Stdlib6ZArith6BinInt1Z2le!sB<3sub!xjq=FPRINTF_DEPTH!uS_:StdioFiles;GLOBALS_TOP!u^>t!u^=pow!tZj9ssp_cells!xj[3Mem7mem_inv!sj[2FP4frm!|RBD!zh-_in_rang!}G93and!#7m?Z01!t:A:bv_modulus!#6S;4list00C!#::Z5Monad5implM!t3=prod!#7^-!sF3unit00!x}W6Common7P!{W$L=!s-%_pieces5outsk!|\q:OUT!#8[%!t#b!tz'bridge<FLUSH!t$&K!vhA1K!x=A1I!#='9?!s<2>Riscv!sE+=machine_state!#<9c9F_f!vY%Dv!s/&!#<5&postC!u;;3sn!#7l[6MState2MS!#8VamkRK!#?pB2!t2[8PropExec7seg_rom!t{\ITree?impl_epost_monoI!st[Nodes4node!~qY!sk,7at_node!#3_bmbi!x{Y!sk%Stdio=!z3'!~s$!ssb;!#C5,!#3`pA!|2'diag!|0$K!#6/@1!|P=fst!#4Lo!va'!s4%!zla9!zl$!zf$:!sn_3Exc3exc!zi^!sn$5!|G$!#<r74Tru!#5^d!#871!uu$tforall!t$pBoutsk!#Jb%leavesK!w$i!#9g2!v</1!t2j2!#9dk?vf_to!|U,!~Pb>!{b&!t+&!tul!~N+gen_proo!t%m@!t%/stm!uy]!#Vz%6s!vm$K!smb!#Wi+1!w[b<!#7s$_usage!#Q%k>A_FMT!s{%_r2!#S/9x!#3x\3Mem8bytes_a!#A7=app!t0W!#G3%<F_fmt_fp_lib2zb!#D\A!u]-5Lists7ListDef6Forall00!#O';6modulo!#OK<opp!sC=ad!#=p\6Prelim7zlength!vL^5FmtFp7INT_MAX!xa9or!xaa>!xa'_bound!vn=of_n!y/>6!ud&!{VaD!#?^'core_c!u}$9zb_!t+%!#Ne;3nat00C!v@76eq_ind!sB23Nat!xT$4!uf&!yv%4List:!t;%_app!#O^e;!#;O%fmts9!}y+I!t#e<!t#&model4parg00K!s}x1!#X\d_kit2<fmt_!z-'!#=N72eq!#e==4bool!#Vw-!sF81!#BR\mage:ro!tr&b!y3+9micromega;ZifyClasses7rew_iff!sMB5mkrel!zZ87iff_sym!}+34Znat5Nat2Z7inj_iffK!{a@2!tRB9and_morph!sOB!|<$ff!t|88iff_refl!sjCmkapp!taC3inj!sI68ZifyInst7Inj_Z_Z!v|Ea!#7p,5!v^$8PeanoNa!~E,!w#B!sIA8inj_succ!sJ>9is_nonnegI!u#5:ZM!u2,!s`$!zU$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01K!t8L!sQ77EnvRing5PExpr!stF3Op203!u&<8B!t<&C!wS@CZ!sT$Checker_sound!sXA=!sX0C!wg<4find!#4w;:comparison!#4}=!sL/2!sLH3!#>b75False!#;e99!sC$_ind!#IYk>!#PO$!#gg$!#6D,!#<Q,7!sI%b!#?5;4andb!#B~<le!sC?tb!#9S73and!#P>92ex!z38!|},2!|}F8!sJF5!{dE!t9G3!|0I5!vD<>pow_po!#4c&!sN<:pow!sJ'!tA59SatDivModCZ_mod!sP&!s{C7div_mod!zP83no!#qR=mul!sC=div!sC<=mod!ug$!#Ff@!sM$neg!sM25!ue$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!#?}Y9LiaTuning9zify_done!zi@3!yVF6!zEE!sm7!#:g:2!zMD5Psatz!tF8!sO82!#A#@1!tkN!#9gE4!sIE7!#e%p7args_ok!#s`sCp!s4/!#W+%!z9Z4Step8rw!#za%!#I|^F_syscalls7got_ssp!#ly[Cells4cell00K!skf1!uOj9ssp_guar!#5-85proj1!sA=2!#]Yl2!#]YaB!yS&cannot_open!#]_kD!#]_$!t%-_r2!#Snq?!t02!|stI!|s1!t9-!x3m3!x3bA!tk&read_error!x2lC!x2%!t$,!x1u>!t/1!x0tH!x01!t8,!x/m4!sqm5!#m?b!u]&too_big!xwl@!xw%!s}&!xtu;!t+-!#]rx3!yptE!yp1!u4'!xzl6!sqm7!#7|l!#~`/stmt_r2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

(* build-time tuning: cheaper store / call bookkeeping (Lib/StoreFast), local to this file *)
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

(* ================================================================= *)
(** ** The stderr sink meets the §1 interface *)
(* ================================================================= *)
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

(** flag facts for stderr (flags & 40 = 0: F_NOWR and F_ERR clear) *)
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

(* ================================================================= *)
(** ** vfprintf on stderr *)
(* ================================================================= *)
(** [sm, lane P] the stderr FILE as vfprintf LEAVES it: the lent buffer given back, wend = wpos = wbase = 0 (Stdio_iface.stderr_wfile0
    follows: the next fwrite(stderr) of the run needs it; UT's [stderr_wfile] forgot the three zeros) *)
Definition stderr_wzero (m : mem) : Prop :=
  exists (flags mode : word) (tail : list byte),
    rw_cells psegs m RSTDERR (file_cells flags 0 0 0 F_STDIO_WRITE RSTDERR_BUF 0 2 mode 0xffffffff tail)
    /\ Z.land (bv_unsigned flags) 40 = 0.
Lemma stderr_wzero_wfile : forall m, stderr_wzero m -> stderr_wfile m.
Proof. intros m (flags & mode & tail & H & FL). exists flags, mode, 0, 0, tail. split; [exact H| exact FL]. Qed.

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
      /\ stderr_wzero m'                                   (* [sm, lane P]: was stderr_wfile *)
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
            F (Z_to_bv 64 AddrP.f_vfprintf) fc None m (seg_rom psegs)).

  Theorem vfprintf_stderr_proof : vfprintf_stderr_stmt.
  Proof using FLS FWE.
    unfold vfprintf_stderr_stmt. intros until canary. cbv zeta.
    intros -> -> -> SF BY HF P1 VAA AOK PP FPC ST LO GLO QHI SSP MI FRM HA0 HA QVA VAHI.
    unfold VF_FRAME, VF_DEPTH, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Pf.F_printf_core_common.zb_length fmt) as LZB. rewrite LZB in AB.
    pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2. cbv delta [psegs] in SSP1, SSP2. fold psegs in SSP1, SSP2.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z m) as MU1.
    destruct SF as (flags & mode & e & wend & tail & FC & FL40). unfold file_cells in FC.
    (* the model's pieces are printf_model's binds re-associated *)
    apply (printf_model_outs psegs OUT_stderr (OUTFP_stderr (St:=St)) fmt args ps r (fun _ => FLUSH_stderr) _ _ _ PP).
    match goal with |- Monad.implM _ _ _ ?Q _ => set (QQ := Q) end.
    ienter.
    (* [comment removed for export]


 *)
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
    (* pass 1 *)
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
    (* FLOCK; olderr; flags &= ~F_ERR; buf_size == 0: lend the internal buffer; __towrite *)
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
    (* the frame: the va_list cell, the lent buffer, the rest *)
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
    (* pass 2: printf_core on the (buf, st) sink *)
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
    (* ret; olderr & F_ERR; saved_buf != 0: f->write(f, 0, 0) — the indirect call through the FILE's write field *)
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
    (* if (!f->wpos) ret = -1; restore the FILE (wpos = wbase = wend = 0, buf = saved_buf, buf_size = 0) *)
    do 9 zs.
    (* if (ferror(f)) ret = -1; f->flags |= olderr; no unlock *)
    zs. zs. zs. zs. zs. zs. zs. zs. if_lit.
    (* canary, epilogue *)
    zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
    do 9 zs.
    (* the frame back *)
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
    { exists (Z_to_bv 64 (Z.lor (bv_unsigned (sx32 flags4)) (Z.land (bv_unsigned (sx32 flags)) 32))), mode4, tail4.   (* [sm] stderr_wzero *)
      split; [unfold file_cells; exact FC4|].
      rewrite (sflags_olderr0 flags FL40). rewrite unsigned_lit; [apply sflags_final_40; [exact FL32' | exact FL8']|].
      rewrite Z.lor_0_r. pose proof (bv_unsigned_in_range 64 (sx32 flags4)) as R4. unfold bv_modulus in R4. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R4. lia. }
    split; [exact SSP1 | exact SSP2].
  Qed.

  (* ================================================================= *)
  (** ** fprintf        : the varargs shell (frame 80: va_list cell +0, canary +8, s0 +16,
         ra +24, a2..a7 spilled at +32..+72 = the va area) *)
  (* ================================================================= *)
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
            F (Z_to_bv 64 AddrP.f_fprintf) fc None m (seg_rom psegs)).

  Theorem fprintf_gen_proof : fprintf_gen_stmt.
  Proof using FLS FWE.
    unfold fprintf_gen_stmt. intros until canary. cbv zeta.
    intros -> -> SF BY HF P1 AOK PP FPC ST LO GLO QHI SSP MI FRM HA0 HA.
    unfold FPRINTF_DEPTH, VF_FRAME, GLOBALS_TOP, STATIC_SPLIT in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Pf.F_printf_core_common.zb_length fmt) as LZB. rewrite LZB in AB. unfold zlength in *.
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
    (* vfprintf(stderr, fmt, ap) *)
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
    (* canary check, epilogue *)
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

(* ================================================================= *)
(** ** main's diagnostics: Ref/F_printf_iface.v's [fprintf_diag_stmt] *)
(* ================================================================= *)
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
  repeat (split; [first [assumption | apply stderr_wzero_wfile; assumption]|]). exact Est.   (* [sm] the post is stronger now *)
Qed.

Theorem fprintf_diag_proof_r2 : forall St : Type, @fprintf_diag_stmt_r2 St.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_F_fprintf ()) [] "#&xmp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3p200g0000S10g001;S11g001^S12g002<S13Q!s%1g002aS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%|g003FQ!tt$42S1<!tk$!tc&=O1Q1;O2Q11Q12Q!td%>!s;$g004W!s>'!u-$?O1S1@O1pB1000fSg0059S1A!sS%5Wg0079g008^f5O1g00:9S1BQ1;fNg00:SS1CQ1:g00;9S1D!vH-<!vW1<!s21<!s2-!u,&EO1!s$AS1FO2O3g00;WS1GfYf7fNfMf5g00<mS1HQ1:fWO2O6g00=Wg00>YS1If8f6Q!sC%XO2O4g00?aS1Jf7g00@=S1K!sD&YO2S1Lg00@ZO2O2Q1Jg00B6S1Mf8O2g00CIS1N!sS&[!s8%eS1OQ!un&!u>&P!s6$<!s%'=O1S1QO1S1RO1S1SO1S1TO2S1U!sh$DBf<f9!s1$ESQ1If=!s2$FWf?!w5$GWS1VQ1:f_!s>$HJS1W!th%HeS1X!t\&_O2S1YO2Q1NQ1Yg00ICQ!zB%!uA$g00IlS1[Q1[Q1A!tu%\g00JLS1]g00KQS1^!sC'fdO2S1_Q1Ig00L1S1`g00LQS1aQ1_g00MhS1bfdO1Q1`f0g00OAS1cfdO1O5g00P[S1d!sr,g00Q;S1e!s5%@O4Q1`Q!t;-eO2S1fg00Q[S1gg00RbS1hfgfefdfcfbf^f]fTfSfRfQfPfO!x`$LfKfFfBfAfDg00T@S1i!sw+gf1O3f0OGi203ms'pB0120i212bs!s2$1pB00!~V$T]S1jg00U_S1kfbfaf`f_!t?$\f[fZfYfXfWfVfU!tO8JfIfHfGfFfEfDOOfCQ!{q$Q!{l,!{N+<!{x:!s8%!y8$l!{bAO2S1mfBg00VaS1nQ1;O1S1ofAg00WCS1pQ1IO1O7O7S1qg00XLg00YZS1r!x6%Z_S1s!sJ$!wC$`!w>%tg00[efe!v['Q!xZ$\jfeQ!wx'1O3!sD'g00^7ffQ1Pf0!sF'O4i223buf!vy$2fAO6Q1tQ!x8$_BS1u!x8MfCg00`bS1vQ1iQ1`!x8+I!x1'31p!s1$3!t1$uff!t#&a!wx$!wh7EfAf@fC!vW$aBS1wQ1`fff0O3!t2&!s2$OH!s}'jQ1k!sy&!xyZOOfDQ1mfCQ1ofBQ!w_+S1xg00a_Q1Ifef1!v~+AfeQ1gQ!vGQQ1vf1!v8/42!{O&4Q!t6$c:Q!xh$Q!xc&g00dBS1y!xk%Q1fO2S1zO1S1{Q1aQ1fQ1bfe!~1%1Q1c!s2%!}},!x~,AO4O6S1|Q1{!u-$Wg00eJS1}!t%'!~9,gO2S1~O2S20Q20!sT$hfifgff!u`$`f_!vo8HfDfCfFQ!~2-i!wt%!t'/iO2S2!z]$!~L%!v$%!x6%S22!v=$4Q1yQ20p-0f1g00fNS23Q1Bfh!t&/h!t&5hO2S24!y0$3fDO3i251ri261qn10112500020010126O2!tH-5Q1}Q1z!s%$!xBV!te/g!te'~!uZ%S25!x_,!u]%O2!x[%fj!xX$r!x['!wa${Q!x\,!uP,fO2O2S26p-0f0Q!v+%g!tE:!uu%CO3!uk5!uc'|!uf1!#7]MQ!uE$G!uE7hD!|/1O4f0O:!uH&26!z4%Q!z/+24O2S27Q27!tR&jfh!yz&af`!}k8IfEfDfG!un/j!xt5jO2S28!wD'9!y{5:!y{-7!y{$!vp&i!zz721!vp&E!vp7O2!uH-1O2S2;Q2;!y\&kfi!uJ&bfa!#477JfFfEfHfG!y\2k!uM5kO2S2<!|G+!yh0S2=f2f1O4!#D<$pB1120f0!w9,20Q22g00idS2>Q20O!ux%!x'%!sH%7Q2:Q2>Q27O1f1!sC$!s>$;Q2=!s>$;O1f2O4f0!uh-8O2S2?Q2?!x2&lfj!uj&cfb!#6{7KfGfFfI!uc/l!uc5lO2S2@!#3+:A!t^$?O1f3!tv$g00jlS2B!tg-@O2S2CQ2C!wQ&nflfk!tk$efd!#8h7MfIfHfKfJ!wQ2n!tl5nO2S2D!wQ9!ti$CO1f5O4ei272H!#3o$7i282H1!s2$8!z?$2n210100!y`%!s/$00i292H!sq%9!s}%Q20!|@+!x?-?Q2Ag00kHS2EQ2?f1O2!{;%BfjQ29fFO3!zZ0<O2S2FQ2F!v/&m!v,&h!~V$!#;o6LfHfGfJfI!v/2m!v/5mO2S2G!v/;EQ2Ff2O!z_8`!wt%!~{4DO2S2HQ2H!yo&pfnfm!x2$gff!#=t7OfKfJfM!tx/p!tx5p!tU$!yl8I!tx$HQ1d!tP%!|`%S2J!vx,n!y/72DQ2J!sy$J!w:1!tE-oO2S2KO2S2LQ2L!wI&qfo!uL&hfg!#@B7PfLfKfNfM!wI2q!uO5qO2S2M!~};N!uR$L!uR'Kf3f2O4!wY5!s+$3f0Q2<!}E0!z7-HQ!vH4Q1v!vI%O!vIFO!vI12LQ!tl4Q1v!tm9f0!vp,!yI4MO2S2PQ2P!yI&sfqfp!w%$jfi!#DE7RfNfMfP!tx/s!vx5sO2S2Q!yL9!u/$P!u/'!wm%!#B\+q!yY%O4S2R!v8,q!x872MQ2R!t0$MO!#7;+!y^4rO2S2SO2S2TQ2T!u_&tfr!ua&kfj!#G$7SfOfNfQ!tG/t!u_5tO2S2U!u_>T!u_'S!u_2r!yf&4S2V!w|%Q1Bfr!t>/r!u_'SQ2V!t0$NO3!x+-QO2S2WQ2W!|'&ufs!uM&lf!#OJ8TfPfOfRfQ!|'2u!uP5uO2S2X!#4N=W!uP'Q!uP2sf4f3O4!zK$!#;C2UO2S2YQ2Y!wN&vft!u'&mfl!#KT7UfQfPfS!t|/v!t|5vO2S2Z!wN>Y!t|'U!t|2tf5f4!t|&3!wK%u!v972X!sh'X!sh2uf6f5!sh$3O3fQO3g00lP!uQMfRf6f5f1f0OJ!vI-ZO2S2[Q2[!xL&xfvfu!sz$ofn!#ER'!sz/W!sr$UfT!xL2x!vN5x!#7z,!xI5[!ua'Z!ua2vf7f6!vK&5O4e!sZ$7!s+$!#=7=!sF$9!t4-4i2:1b!s1$!#E/$2i2;1li2<1sn2001123!sg%12;12<!ti%i2=1un0112=01010!#>W$=!tF'!s]1=!sW$>1a!sK$>f0O1i2?1e!#Ee$?0102011112>!sG$5O:O8Q1t!wC%ff!w:&h!#N~%c!w&$!#Ro6GfCfBfEfD!w:'`fh!#Tz&Q1u!#OjLfEQ!#Ta$if2!#Ta'!s2$f1OI!#>B6fj!tt&!#DpKfH!tt,l!xR%fl!#6o%!u$+!#@tO!u$$m!sq&m!#5%$S2\!u7+mQ2\!u85!s+$<f0fi!u8&!#IlU`fk!tE&k!#<:%!u9%f0i2@2H!#Uy$@!z3/!yQ-0!yQB!z0%>O:Q1]feQ1I!#[t$mifef1O2fAQ1ufe!}7+\f[!#Xv7Df@f?fBfAOFQ1xO7S2]ei2A1!#Yz$Ai2B2p!#`7$BQ1\Q1qQ2]!vF-Bg00o7fdf=f<O3g010R!#bj$0Q1Gf0fC!wd$A!#dF%cO2S2^O6Q1]fg!u%'11lS2_fg!u+$C!#TUQOF!#[l%!#3s6!#[pKOOfFQ1mfEQ1ofD!#[l,2`O7i2C2DA!ud$Cf!#3n'Q1Gg0133S2af0O1fD!t<$B!u_&dO2S2bO6f4g014>S2cf1O1Q1WQ!#ks$\!#b{$g015JS2!sT$e!v]$6bS2f!t2$@O1S2gQ2!#Zs$17<S2hQ1IfF!t1&\O2S2ig018AS2jQ1@g018^S2kf2O1g019iS2lQ1@!t8$?Q1XO2S2mf0O3S2nO3O4!s~%:IS2oQ1A!s%$WQ1NQ1Xf0O2Q1Nf0!#dk,9O1O1S2pO1S2qO2O2i2D1c!y/$DS2r!~o%!#j%$1:jS2sg01;JS2tg01;gS2uQ2uQ!t~$<DS2vQ1Af2O2S2wO2!t4$4O1O2S2xO1!s5$6O1S2yO2Q2vQ1@f0O2S2z!#Aw%NQ2wQ1Kg01=LQ2qO2S2{!sA$g01>US2|Q1J!t<$xQ2zO2fDO2Q1J!vU&fO2S2}Q2i!#mj$W!s@$M!s6$!s]$xQ1UO2!s$/i2E5slack!uc$EO2S2~Q1]Q21!{$%Q1a!s2$bfiO1Q1`Q2cf2O1Q1cfiO1O5!#:;-i!#Y>'EO4S30!sU$8!#?O%!#SlX!#7p%!#?5-!#jq%S31!|'&!#8-&!|/XOOfHQ1mfGQ1ofF!|'-32O7f0!{8&^Q2eO3Q2fQ!zs'Q!zn%IQ1YQ!z_$Q2kf5O1Q!z=+Q!z8%2rf5!yT'Q2sQ2t!x+$u!s_$!y@$5O2S33!y@034O1Q!y8%!y-,33Q!xy&Q!xt+34!xt%G!xt/iO2S35Q1Y!xt1!#qj$JQ34!xt4!xk+36!u[6!s~'`O2S37!ue,6!ue96!ue837!ue&6O2S38!ue19!ue78!ue69!ue%H!ue/jO2S3:Q37!ue137!ue&9!ue:S3;!{P$G!{P-GQ1bfm!{P+6!{P%m!{P3m!{P+IO4S3<!sU$D!#UM_!{P?=!{P&!#>V&!{XXOOfLQ1mfKQ1ofJ!{P/>!{P$!x`/L!vy&bO2S3?!x`,8!x`98!x`9?!x`&8O2S3@!x`1A!x`7@!x`6A!x`%J!x`/lO2Q3?!x]2?!x]&A!x]4S3B!uQ,MQ2^!uG,!z7$l!s3$m!#H^$O4S3C!uT09!uT82^!uT&9O2S3D!uT1E!uT+vQ1@f!s:$F!u^,D!u^6EQ3FO2fK!u^/mO2S3GQ2^!ua12^!ua&E!ua2S3H!{8$M!{8-MQ1bfq!{8+:!{8%q!{83q!{8+MO4S3!se$2S!#T[_!{8?J!{8&!#\;&!{@XOOfPQ1mfOQ1ofN!{8/K!{8%!x_$O!vk&eO2!xf,;!xf/3!xf'L!xf0<!xf9}!xf&<O2S3M!xf1N!xf14O2S3O!xf,M!xf6NQ3OO2fN!xf/pO2Q2}!xc2}!xc&N!xc4P!u,0=O3S3Q!u06!t&%gO2S3R!u:&=O2S3S!u:1T!u:15O2S3U!u:,S!u:6TQ3UO2fO!u:/qO2Q3R!u:13R!u:&T!u:0S3V!zu$X!zu-XQ1bfu!zu+>!zu%u!zu3u!zu+QO4S3W!#S;&!zu$!#T_K!#TZ/!zu?X!zu&!#[,&!z}XOOfTQ1mfSQ1ofR!zu/Y!zu%!x8'?O3S3Z!x863:!x-&@O2S3[!x-1\!x-18O2S3]!x-,[!x-6\Q3]O2fR!x-/tO2Q3:!x-2:!x-&\!x-2^!z,<kO2S3_!t}&AO2S3`!t}1a!t}19O2S3bO2S3c!u$'`!u$6aQ3bO2fS!u$/uO2S3dQ3_!u'2_!u'&a!u'-S3eQ1]!#Z/-yO2S3f!z@,3fQ1bfy!z@+B!z@%y!z@3y!z@+UO4S3gQ!#[-0zO2!zL&|fzfyfxfw!yT$!yD7[!y6$Y!zL/|!zL?h!zL&w!{N+!zTVOOfXQ1mfWQ1ofV!zL/i!#G#$!z92G!x:&C!w+%!x7'!x41;!w&%j!x1&!sX%DO2S3k!x;5!yE/nO2S3lQ3k!y;1m!s~&<O2O2fV!xd/xO2Q3l!xa2l!xa&m!xa0n!t]0EO2S3o!t]$S3p!t`<oO2S3qQ3o!t`1r!t`&=!t`$W!t`/!y`$sQ3q!tc2q!tc&r!tc+S3t!zD2}O2S3u!zD-uQ1bf}!zD+F!zD%}!zD3}!zD+YO4S3v!zD2~!zD'p+01Af~f}f|f{!yO$!y?7_!y1$]!zG-!s^%!zJ>w!zJ&{!{L+!zRVOOf\Q1mf[Q1ofZ!zJ/x!zJ%!x&'GO2!x#&y!x#<rO2S3z!sW&H!zl1S3{!x-&@!x-$Z!x-/|O2S3|Q3z!x-2z!x-&{!x--}!tM<sO2S3~!tM&I!tM240!tM&A!tM$[!tM/}O2Q3~!t,$41!tM-!x2$JQ40!tM&S42!yS1p+01BO2S43!yV,43Q1b!s?%!yY'J!yY$!s:&!y\0!s:$!y_+]O4S4!$A81p+01C!yb/E!s8$!s_$!y9$p+01@!xs$!xc7!#fD$a!yn2E!yn>45!yn%!s~%!zv'!yyVOOf`Q1mf_Q1of^!yq-46!#<c$!x213d!x$&K!x$1!w}&C!w}$]!w}-!to$O2Q3d!wb%7!x$,!xE%vO2S48!sX%!t2%48!t2&L!t22!xN'9g01>oQ1Ifa!sk&wO2S4:!#FE+M!#FE-EO3O3S4;fAO5S4<!tO'XQ4:!tE+4:g01@:S4=g01@ZS4>Q1@Q4;O2!tH%OQ!$J1%9O1S4?O2S4!|0$S4Ag01A:S4BfNO1Q1Bg01BXS4CQ!si%2kfN!si$4>Q1AfNO2O3S4Dg01C7S4EQ!sO,!u2'O!u2/GO3S4!$+,$4C!u0,!ul%zO2S4GO2S4H!u='GQ4=f0!t?%!to$i2F1n!yQ$Ff1g01CSS4I!tj,O!tj+@Q4F!uH%Jg01C!t\/!tO$6S4K!tO,3s!vY+3sQ4=Q4J!tC-S4LQ!uR0kfP!sE%!u:4{O2S4M!wN,M!ss$If0!sa'!v$'IO3S4NO2!wX&!t7%!uO&!sS%AfPO2S4Of1O6S4PQ1WQ!v71Q4IQ4O!t#3HO3!s|2S4QfSp+01Gp+01F!~-+D!~38!}3XQ2dg01DIS4RQ2lg01EbS4Sg01G9fQO1Q1eQ4SO1O3S4TQ2c!s:$2u!z@$!$K<'4O1O1S4UO1S4VO1!|C&QO2S4WO2!#jh%Mf_g01HPS4XfeQ2dQ4RfWg01IdS4Yg01J>S4Zg01J^S4[O2S4\Q1BQ!s9$K>S4]Q1IQ2dQ2kQ4RO1O3Q4[O3dg01LGS4^!sR$!xT-Q!#7l$_!wV&!tZ$`O3Q1BQ1A!wH$_O1S4a!s1$`O1S4bO3S4cg01LnS4d!y7$A!s|%O1Q4=!s`%O1!t4$Cg01MS!ss+f1!sI$!{U$!t1$4Cf1f0O3g01N0!#pQ$O3i2G1y!y>$Gi2H1x!s1$HQ4_Q4aQ4Y!sq$aO2Q4`Q4b!s7'bO2O<f2O4S4eQ4cQ4^!{a-|O2S4f!{d'|!yo'!uh$RO2S4gg01NSS4h!v7%fJO2S4iO1S4jO2S4kO1S4lO2S4m!z/$S4n!#<>$!s{/2u!s~$gO1S4o!s4'!sj$p!#E3,2!zr-qg0!{%$fQ4n!sq01Af!#93$H!sn$!#M\$u!#lV%!sn$!sD%S4rQ4pO1S4sO2S4tO1S4uO2S4v!t2$g01O[!t,$fQ4Yp-0Q4fO2Q1B!s1%Q4fO3eO3Q4d!#mo&J!tI/!s4$Q1Ag01PAQ1J!wf&!#{r$G!w\'mQ4vg01P_S4w!sm'!s%-2u!sy0!s18!sJ$!x4$Y!t=%QE!tH+QhQ2u!tH&4O2i2I1m!s]$!$#Q$FQ3|!x@$!xt$3|O2Q4lQ4ug01RLS4x!z]'!t,%=!z^$!tR84C!y`'!#74%!s>'kQ4tQ4w!{5%!su/g01S1!sz&4=Q2ug01SQQ4gQ4o!sr'oO2Q4jQ4sQ!tY%!se+4h!s`'rg01T4Q4iQ4p!s]'pO2O<OBO<OBQ4@!s%$!s?%@!x,$!s1%Q4@O3eO<O6f1O4S4yQ!yg$TXS4z!{,&KO2S4{O1S4|!#</&=Q4{!~Q%}Q!sN'Q2kfT!s;%~O1S50!sS-~!s>$51!sS'AfUO2S52O1S53!sN,52!sN%4Q1eg01U=S55O1Q1[Q55O1g01UiS56!~w$g01VGS57!s3+eS58g01WIS59!s;'X4S5:Q1`!#yp$XSS5;g01Y3S5<!wA%Y^S5=!vk$XO2S5>g01ZAS5?Q!s<&!$aB-!$[Q-!s//8!$[=:S5@O2O4Q1vO7g01ZhQ!th&Q5;O2S5Ag01[Jf0f2Q!#6|,\<f0f!~>$!#6o%\h!to%f1O3O4S5Bi2J4__ffpB212Ji2K8__varmap!s8$Ki2L5__wit!s5$L!v}&5@O2f0i2M7__arith!sD$Mi2N5cstr1!s5$Ni2O!s5$0!s5$Oi2P4cstr!s4$Pi2Q3AB!sA%Qi2R4LZS!s4%R!t3&2dO2e!#AC$]GS5Cg01]mS5Dg01^SS5EO3Q4EQ5CQ5D!s+$Cp-0f0g01_9S5FQ23Q5Fn0112D0003!$0{,?Q2BQ5Ef0O6Q5Fg01_VS5GQ5Ff0O2!tQ$A!#4{%5!#>9&2!#F1%Q4R!#6-'d!wP$`5S5IQ4R!w=/aMS5!#4X+aig01bG!#{d%g01bdf0Q!#{Q$!t6$DS5KQ4R!#;^&O2Q4\g01cAS5L!#s85fQ3|!#Cp+R!#mL8R!#mL8|!#=w%R!#G<0S5M!#mI5!#:F%!#ND/5M!sH$S5Nfd!#Hp1GO2S5O!sY$!s[/5NQ1F!#Bz'1F!#?f&!$d&&4V!{L/PO2S5Q!sk8KQ1KQ5O!sf1lO1S5R!sd'SO2S5T!sH1!s%%Q!t3/UO1S5VO2S5W!tg+5WQ5SO2!tH:!s{6R!sx/!~P$Y!ss,Y!vk%!ss'JQ5M!#pH3!xn+ES5ZO2S5[Q23g01c\S5\Q2gQ5ZfIQ5L!xe&eQ4M!xe,QO1Q4N!}{%]!xh0QO3S5!#aj64MQ4b!xd1_!xd'4=!#7F%IO2O1S5`O2S5a!xv,4MO2S5b!xy1_Q!sN%cfc!xy2FO2S5d!s\&eO2S5f!vp-c!y#+5Q!sJ&gO2S5h!sJ1!x^%d!w]$S5iQ!wx%j!w',j!wx%!sh%kO2S5l!sh35iQ!wb%m!s],m!ui&!s]$nO2S5o!sW$_!wh$S5pO2S5qO2S5rO2S5sO2S5tO2S5uO2S5vO2S5wfEQ5LQ5^Q5vfA!s1$aQ5uf=!s1$bQ5tQ!#Cz%yQ4qQ4|Q4}Q50Q51Q53Q54p-0!~}$eQ!#:21d6S5xQ1Af!we$yQ!#:2+dTS5z!#8C+!#:$%Q5;g01e8S5{!sB7Q58!s=9<Q1A!#:6,3!s%F!#:E-!$wHCO1S5|O2Q5?g01e\S5}!t9$4O2S5~!#:e%S60g01f?S61!ts7f3O6O7S62Q1nQ1`O1!uCB>g01fcS63Q!t0+O8Q5AQ5B!#:{$!#:o$!#:f$i2S4__x!#Dg$Si2T4__p!s4%T!wc'!|O$5|f0O2S64!wX$65!$4U%1O2!$:%,S!s+$T!#fO%!#]>+p!#[{%66!|o'AfW!|o$67!}?068!z:%69Q66f:O3!#<>$!#<5$S6:!#</$!#<#$!#;x$!#;p%5LQ5fQ5s!z,Ag01gJS6;Q1PQ1TO2S6<!~6&1PO2S6=Q!#ST%TO2!s?'U!uX-000S6>!sK'!sY$?!#4Z$h2S6@!s}%f1O3!#\G$i2U2H!$E1$US6AQ!sS$!sd'!s~/!sF$Bg01hVS6C!#oD1p!#^M%!vX+X!#Y>&!#j5+S6D!~'$S6E!t-&6!$6q&X!s?&F!s4's!t-6E!t-/Z!t-7G!sm$!v&3HQ!vk%4?O2S6IQ!v`+4?!v`+4@!s\3J!v$&!vP%4?!vP,!vJ'K!vJ0!sh0!sF$Lg01iG!u?,5d!u5,[!u55!uy&Mg01ih!#Ht%2yQ1XO3S6!#\X$!s9$!su+O!su,\!v+7O!#Jr$jAQ2yg01j^S6PQ6O!vB&Q2s!s3'S6QO2O3!up'Rg01k;!sC,S!vB&2yO!#g''!wi:H!wi/]!tc7T!s{&U!wA%6U!wy0S6Vg01kbQ!sN+!#ne$!u}$!#@x&2y!tK9I!tK/^!tK7!y}'!#>:%6Y!s}$!tK,Zg01lIQ!sN+[Q6N!w=&6P!t@6J!t@/_!t@7\!vT&X!v},]g01loQ!sA&S6^!t3,!uM8K!t3/`!t37_!t3%6_!t3,`Q2Bg01mUQ!sD&S6aeS6bQ6aQ1!#Sk1!#:v3naS6c!uk$!s+$!#;&$4O2f2Q!#NB%O4S6df1!sG05O2S6ef3!sJ,O4!#;Y&Q!#;T;o?S6f!#;TSg01ocS6g!ts$!s+-5~Q!#:[%3!#7T'hO3!#<',!vS%3S6i!sP'<!s;-jQ5?!s>'!uF$k!#:;%!#:mA!sX%=O2!sf$!#:p'7S6l!#;W'6l!#;$<!#:x&V4__x!#E>$Vi2W4__x3!s4$Wi2X4__x4!s4$Xi2Y4__x5!s4$Y!x=1A!#l01f0f!yH0S6mf2O2f3!{k$f4f0!~m%!s[11f!#K:06nf3O2S6of4!s^%5f1!#6i/!#<G&V!s+$W!s+$X!s+$Yf0!{4,WO2S6pft!#FC+Z!{'%q!{K,b!s8%r!s\,MO2S6sfFO6!#<Z$!#so7p+01LO2S6!t'+Afa!|>3!tF,Y!sA%S6uf!#iQ%!sl+VO2S6vQ6tO2O2ei2Z2H4!tG$Zi2[2H!#>/$[!s+$7!s+$8!s+$9!s+$AS6wi2\7__sat1!#QY$\i2]!s7&!sc%]i2^!s7&!t$%^i2_!s7&5!s7$_i2`!s7&!uk%`!s+$N!s+$!#?D:hQ5r!#FKC!#FN8Q!#F?+!}d:Q!#Cd,!}j:!#DK94O6S6x!|RA!}w&!}_%FO2!s1&5PO2O3!|e2!|WC!#DI$i2a4__p!|]%a!uo,65Q2|f3Q1JQ5Q!{+:T!s+$a!#DS'68!yO,O!yj'FO2Q!#D3&!x4%!#D3'y!wm@lQ5q!wmAQ6<Q6>Q6AQ6BQ6EQ6HQ6IQ6JQ6KQ6LQ6MQ6RQ6SQ6VQ6WQ6ZQ6[Q6]Q6^Q6`Q!#8572lQ55g020Fg0212S6zQ1Ag021[S6{Q!#b1%hQ4hg022DS6|O1O1S6}!ua$!sS$Q!sN%6}O2Q!sY+!sN$2O3O3g022cO2!yn'O3S6~!ys+!#9F%!#9&,!#8s$f3Q6eO4O4S70!z=C!#7%E4UO2S71Q5?g023OS72!tE$k!#MT85U!#Ln'73O1S74O2S75!#Z=$vO7S76!#L=+!{y:!#:ZTQ!#9\$71!#9QG6k!#9I277!}<C!tLG!v7$!v=25SO2S78O3S79!s9'VO2O3S7:!t{I!}z$7:Q78!}j6!}lHV!#;5$!#;,$!#:}81Jf4Q1Kf3Q74O2O2S7;!#8^%6of5!#:t&!~6$S7<!#:w2!#;?%!#8^&f!xb$=!#Wg$f5!uz&>!#Wf$7!$Lx%2uQ7?!sA$f2!#J~2!#;ABftQ6pQ6qQ6rQ6sflfFO7S7@!#35$!u-'u!#Y7%6v!tO&!w@%S7B!tO,B!#Y7$!#:3%!sf$Z!s+$!#:#<7C!s/$\!s+$]!s+$^!s+$_!s+$!#9HFoQ5p!#4Y~!#4Y6!#3>,!~tE!}ZE!|?o!{~+X!{~%D!{~OD!sc&2y!#:r7!|-k7;Q!{]+!{@%7>!#_?$7E!ye,E!tU$!{6SQ!zx87!v/%S7!#ga+7F!#K[%!zmOG!s/$!zm[!#`SG!#A-4!#L2-2O2f1!#LS,7H!#:3C!#`Y8!#@|Ci!#:B$42S7IQ!#A/+PO2S7JQ12Q1!$+;$7K!#:''LO!{/,7L!yDNT!us-Wf!#RY$!$CV&!s3$n!#[02!xn/!#^h%5|Q66O2Q67!#A#67M!w];O4!s$1Q1WQ!#i{$!#in;W!#K@/7!$Ua1IO2S7!$Ua%!#i[17NQ7OO2S7PfcO2Q5eO!#m2,7P!#E-%g!s<25jO2Q5k!s<3mO2Q5n!v@%7N!#m#7S7QeO4Q2BO4g024US7RQ1F!#ib$fefcQ5dQ5mQ2lQ1;f{!s-&z!s-&y!s-&x!s-&w!s-&vQ1e!%U?$7SO3!s$,Q4TO9S7Teg025kfQ!#7<A1!#IXV!#BA@~Q63!#5_%!#{l5!s%m4UO1!s$[S7U!#JZ'2qO2!#CS,V!|L,V!|LC!uT$Nf0Q1KQ7U!$sD$7!zV$Nf1Q7W!|<1f0Q67f?O2!{z1X!{z;Q1NQ4W!$HF$7YeO2Q4YQ1[Q1^!s%-AQ1AO2!s'2S7Z!$8:$7Z!|'%[f\!xwF!xz5!#50E!xzB!#;['6hQ!#G[/\!w-,\!#4THS7]!tu'J!w:$f1!#Cb%Q1Jf1Q1Kf2!s7&!#4S4S7^f0Q6tfifa!#kR17_!wH<!|Kv60!#?N+0!uoCS7`!vZ$4!#6Z$!#nb2S7af0fif`!yj3b!uH~!uH4!~mG!#:>+c!xf,c!uuEd!|q,U!|f'!#9|2S7e!xI%_!u}3f!u}<5Lg027PS7gQ1Ifeg028VS7hQ2lg029eS7ig02:jS7j!%&:&2;oS7kO2!|g&i!#<f$lO4S7mQ!sm&Q7kQ2lQ7iQ7jfb!sP/O4S7ng02=@S7oQ7mQ7nfXO3g02=[S7p!s8,O4S7qfWfVQ!$-#$1!#wq<2p!#5,4rO1S7sQ2dO2dQ!$-i-!#^&&!$-l$!#^'&!st-73!sn/tO2dOl!$RN4IO2S7!$X~,7u!$RN%IO!$RN&QO!$RN&I!$RN5I!$RN'dO4S7!$Y/1!#jM&!$RN'L!s8$!s_$p+01Hp!$Gd&!$GU$!$G?7jfffe!%`V/!sp$!$RT=7w!$RT+!$HjtOOfgQ1mffQ1ofe!$Ri,7xO7ei2b2A!{h%!}l%bi2c3LZS!s3$c!s9'd2G!$40$di2e2DJ!s2$e!%?%'110!%?%5Ai2f3LEN!s3$f!%7c'!sS<g3SLK!s3$g!sSEh2HF!s2$h!sREi2BY!s2$i!u$C!s+$E!sx712H!sx-j3Ha!#}s$j!tM=O2Q1]fh!zm&2_fhQ2af1O1O2fD!%@=QOFS7y!$_[%!%-~]fHOOfGQ1mfFQ1ofE!x}/zO7!%DO$Ci2k5argv!ue%kf0!#77$1AO!%89$2>6S7{!%89/!%8/&2?AS7|!%8/92@SS7}O2S7~O3Q!%3@A7|!%3@030Q31Q!%0v1!so$!%-D'!%'hA7|!%'h03<Q3=Q!%%F+!$~v$3CQ!$|FA7|!$|F03IQ3JQ!$y|%3LQ!$wH$3QQ!$u?A7|!$u?03WQ3XQ!$ru%3ZQ!$pv$3cQ!$n|$!$nm;7|!$nm03gQ3hQ!$l?%3jQ!$j$$3pQ!$hN$!$h?;7|!$h?03vQ3wQ!$ec%3yQ!$d,$41Q!$bi$!$bW>7|!$bW344Q45Q!$_f%47Q49Q4<Q4AQ!$\R%4DQ4KQ4LQ4PQ!$WP~!$WP%7}g02B1S80Q4TQ7|!$W245O1S81O1O1Q!$Vx0Q4XfeQ7}Q80fW!$BD'Q!$VT$7}Q2kQ80!$VT+!#A'0!$Jm,SO1O2S82O1S8!$JE,8!#rQ$84!sS+fLO2S8!t^$6!sN-5!sN%7!#At&!#Aq2!#Ux$!#Av+!$4[@Q!$J6/!$J#4!$JB47O1S8!$J>%S89!#>M2O1S8:!$JA'!#BI:!uF&8:O2f0!#Av-!#As;!sW%7}O2e!#?J+7!%'-%Q8!#xx$!$G5%Q5IQ80!wj,!$G'$5KQ80!$F[/Q5LQ5[Q23Q!$@w05]Q!$<IR83Q84Q86Q87Q!$5~R!sb/!#c>5!#c8-CQ!$2h%S8;!v1&6GO2Q!$3e'6Q!$2L18<Q6w!tL$!#eB^!#wd3!uf0!#sYQ!ufM8;Q8<Q!#gRv!tRT!#a7l!tI/!#]3M!#Zo+Q7TeS8=g02CP!#Yc1!t&0!#U;<7YeS8>O2Q!#TS3!sg0!#QZ;S8?!s\=!#On;S8@!s\=!#MM;S8AQ!#Kd/7s!~e$d!~e0!#K1'!~h$1O2Q!#Jm,!#J[>!#8R%!#J[-7vQ7wQ7xO7!#gC$b!s+-!#GB%!#G<$!#G6H!#G/H!#G$H!#FzH!#Ftn!#FmU7{!#Fm'7yQ!#E8/l4path!s4$l!#E74E;S8B!#E78FFS8C!#E7:GWS8DO2S8E!#E7D8C!#E7E!so$!#E7J8C!#E7h8C!#E7h8C!#E7h8C!#E7h8C!#E7k8C!#E7~!#E7f8Dg02I4S8FQ4TQ8C!#E7,5R!#E&98DQ8F!#E&48DQ2kQ8F!#E&9!#:`4!#D9o!#D&1!$T&&!#Cw8G!#CwKG!#CwQ8D!#Cw/8D!#Cw&F!#Cw3F!#Cw6F!#Cw08=g02JRfQQ!#;E+8?Q8@Q!#9\58D!#9\/8D!#9\,F!#9\P!xw&!#9\~!#9\~!#9\~!#9\Z8B!#9\9!#9T-Gg02L<S8HfBfYfXf@Q3?O6Q5GQ1]ff!su,fQ8HO2fBQ!&HSPOFS8I!#Z>%!%kC]fFOOfEQ1mfDQ1ofC!#Z>,8JO7f0O!$>$$C!uG%MGS8K!uG0f2g02NRS8L!#;e+Z!#;e'O`S8MO2S8N!%$L'2sQ1L!%2$,8!#Pc$O!#ey4!s%57r!~a5!~e%PO3Q1]Q1~!{o,1~Q1bfg!{l&LQ1cfg!{e$!%?~,g!#eu'CO4!wW$!&7v$!&A0Z!#eK<Q2`!#=~,\Q!v012iQ!ux$!u>%VQ1:f!%M&&!$[z$H!s9&S8QO2Q1NQ8QQ!&W6$f6!%_Z\!xx/Q8Mg02Q:S8RQ2lQ4Sg02RUQ8PO!%/m-8S!vi$!#T_&!#WU$O1fF!zX$2fBQ4XfHQ8MQ8Rf:!#9N3MQ2kQ8!%/$,!#VCy!&Uu98!$yS<8T!#9?KT!#9?+!s9'M!#8y0M!#8y&RO2O2S8U!#8|/R!#8|6R!#Uu31W!xn,8P!xd&P!y>$O2S8V!|^-!y4$^O2!y[,S8WO2Q23Q5LQ8VQ8W!w/E!$j]V!wF-8PO2S8X!$7aG8XQ63Q!$1Z$7JQ1>!#{o'!wD>8V!w<'!&G1$BO4Q!$,1$!$=}$!u|%hO2S8Y!$>/$8ZQ5VO2Q5SfHfFQ8YQ1KQ8ZQ5XO2!$,-%^!s-&]!s-&\!s-&[!s-&Z!s-&YQ!$,N18SO9eg02SlQ7[f?Q7]Q7^f0Q35fGf?!#|a&Q7`Q7af0fGf>!#wT&Q7dQ7e!sQ%=!s;+5L!#vT%HQ7hQ7lO4S8[!s9,!#vg,EO!#vg08\Q7oQ8[Q8\f;O3Q7p!s3,O4f:f9!#?>,M!#?>+8U!#?%&i2m2R!tW%mi2n2HupB012n!#;aH!#:j0KO2fBQ8IQ8J!#;]'!#92$USS8]!#;SD]!sg/!#9v2V^S8^!sjE^!sj9i2o1dn0112o01071112k1112l!s'$01!s$%f:O1i2p2F!#Yn$pi2q2BR!s2$qQ1]fc!t9,cfbO2f?Q1ufc!#6t'ZfY!#<X7Bf>f=f@f?!&%m'!#=HYfEfDfCOOfBQ1mfAQ1of@!#=N+O7ei2r2Rq!u$$ri2s3FRM!uw$si2t2M!%6b$ti2u3SSP!s3$ui2v3QH!s@%vi2w3GLO!s3$wi2x2!s2&xi2y2ST!s2$y!vp'z3Ha!#;/$zi2{2S!#uz${i2|3FL!$-H$|i2}3FWE!s3$}i2~6canar!si%~i302lopB0130i312st!s2$!#uC$Ii322fc!s8$2i331!t,$33i342t6!s2$4i352t5!s2$5i362t4!s2$6i372t3!s2$7i383s1!sz$38i393s1!u'$39i3:2s9!s2$:i3;2s8!s2$;i3<2s7!s2$<i3=2s!t<%=i3>2s!t<%>i3?2s!t<%?i3@2s!t<%@i3A2s!z2$3Ai3B2a!sn%Bi3C2a!sn%Ci3D2a!sn%Di3E2a!sn%Ei3F2a!sn%Fi3G2a!sn%Gi3H2!#xP$3Hi3I2!w;%3Ii3J2s!s>%Ji3K2s!s>%Ki3L2t!sb%Li3M2t!sJ%Mi3N2t!sJ%Ni3O2tp!s2$Oi3P2g!s2%Pi3Q2s!s2%Qi3R2ra!s2$RpB012og02Wif0O1ei3S2S!wu%So").
Qed.
