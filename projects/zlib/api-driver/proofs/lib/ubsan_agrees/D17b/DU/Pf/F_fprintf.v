(*                            split of 2 slow 'do N zs.' sentences into two (                    ). *)
(*                        re-pointed at the r2 diag statement D17b/DU/Pf/F_diag_r2 (                     ). *)
(* reloc14 743c1cea41bbafaa0491cbcb8976fdfe *)
(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [sm, lane P] patched by                  (client needs beyond relocation; see its header). *)
(* [comment removed for export]







 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Stdio Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import F_memset F_memcpy Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_printf_core F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_diag_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_pieces Printf_fmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_vfprintf_stdout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import Printf_bridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg Stdio_kit2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_F_fprintf () := KReplay.lz_vm "#$J6I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec6D!sC$8diag_msg00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z00C;!w,VD17b2DU2Pf>F_printf_ifaceCfwritex_stderr_stmt!t0qFstdio_!t5$_flush!t3v<!u5&wfile!w$25Logic2eq00C!yn@7Z_to_bv!yq>Z02!u/b9F_!{N$r2<!s-$args_r2!thA;bv_unsignedC!|uV3Lib5Frame3stkC:!u8]5DUImg5psegsC56Stdlib6ZArith6BinInt1Z2le!sB<3sub!xjq=FPRINTF_DEPTH!uS_:StdioFiles;GLOBALS_TOP!u^>t!u^=pow!tZj9ssp_cells!xj[3Mem7mem_inv!sj[2FP4frm!|RBD!zh-_in_rang!}G93and!#7m?Z01!t:A:bv_modulus!#6S;4list00C!#::Z5Monad5implM!t3=prod!#7^-!sF3unit00!x}W6Common7P!{W$L=!s-%_pieces5outsk!|\q:OUT!#8[%!t#b!tz'bridge<FLUSH!t$&K!vhA1K!x=A1I!#='9?!s<2>Riscv!sE+=machine_state!#<9c9F_f!vY%Dv!s/&!#<5&postC!u;;3sn!#7l[6MState2MS!#8VamkRK!#?pB2!t2[8PropExec7seg_rom!t{\ITree?impl_epost_monoI!st[Nodes4node!~qY!sk,7at_node!#3_bmbi!x{Y!sk%Stdio=!z3'!~s$!ssb;!#C5,!#3`pA!|2'diag!|0$K!#6/@1!|P=fst!#4Lo!va'!s4%!zla9!zl$!zf$:!sn_3Exc3exc!zi^!sn$5!|G$!#<r74Tru!#5^d!#871!uu$tforall!t$pBoutsk!#Jb%leavesK!w$i!#9g2!v</1!t2j2!#9dk?vf_to!|U,!~Pb>!{b&!t+&!tul!~N+gen_proo!t%m@!t%/stm!uy]!#Vz%6s!vm$K!smb!#Wi+1!w[b<!#7s$_usage!#Q%k>A_FMT!s{%_r2!#S/9x!#3x\3Mem8bytes_a!#A7=app!t0W!#G3%<F_fmt_fp_lib2zb!#D\A!u]-5Lists7ListDef6Forall00!#O';6modulo!#OK<opp!sC=ad!#=p\6Prelim7zlength!vL^5FmtFp7INT_MAX!xa9or!xaa>!xa'_bound!vn=of_n!y/>6!ud&!{VaD!#?^'core_c!u}$9zb_!t+%!#Ne;3nat00C!v@76eq_ind!sB23Nat!xT$4!uf&!yv%4List:!t;%_app!#O^e;!#;O%fmts9!}y+I!t#e<!t#&model4parg00K!s}x1!#X\d_kit2<fmt_!z-'!#=N72eq!#e==4bool!#Vw-!sF81!#BR\mage:ro!tr&b!y3+9micromega;ZifyClasses7rew_iff!sMB5mkrel!zZ87iff_sym!}+34Znat5Nat2Z7inj_iffK!{a@2!tRB9and_morph!sOB!|<$ff!t|88iff_refl!sjCmkapp!taC3inj!sI68ZifyInst7Inj_Z_Z!v|Ea!#7p,5!v^$8PeanoNa!~E,!w#B!sIA8inj_succ!sJ>9is_nonnegI!u#5:ZM!u2,!s`$!zU$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01K!t8L!sQ77EnvRing5PExpr!stF3Op203!u&<8B!t<&C!wS@CZ!sT$Checker_sound!sXA=!sX0C!wg<4find!#4w;:comparison!#4}=!sL/2!sLH3!#>b75False!#;e99!sC$_ind!#IYk>!#PO$!#gg$!#6D,!#<Q,7!sI%b!#?5;4andb!#B~<le!sC?tb!#9S73and!#P>92ex!z38!|},2!|}F8!sJF5!{dE!t9G3!|0I5!vD<>pow_po!#4c&!sN<:pow!sJ'!tA59SatDivModCZ_mod!sP&!s{C7div_mod!zP83no!#qR=mul!sC=div!sC<=mod!ug$!#Ff@!sM$neg!sM25!ue$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!#?}Y9LiaTuning9zify_done!zi@3!yVF6!zEE!sm7!#:g:2!zMD5Psatz!tF8!sO82!#A#@1!tkN!#9gE4!sIE7!#e%p7args_ok!#s`sCp!s4/!#W+%!z9Z4Step8rw!#za%!#I|^F_syscalls7got_ssp!#ly[Cells4cell00K!skf1!uOj9ssp_guar!#5-85proj1!sA=2!#]Yl2!#]YaB!yS&cannot_open!#]_kD!#]_$!t%-_r2!#Snq?!t02!|stI!|s1!t9-!x3m3!x3bA!tk&read_error!x2lC!x2%!t$,!x1u>!t/1!x0tH!x01!t8,!x/m4!sqm5!#m?b!u]&too_big!xwl@!xw%!s}&!xtu;!t+-!#]rx3!yptE!yp1!u4'!xzl6!sqm7!#7|l!#~`/stmt_r2".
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
            F (Z_to_bv 64 AddrU.f_vfprintf) fc None m (seg_rom psegs)).

  Theorem vfprintf_stderr_proof : vfprintf_stderr_stmt.
  Proof using FLS FWE.
    unfold vfprintf_stderr_stmt. intros until canary. cbv zeta.
    intros -> -> -> SF BY HF P1 VAA AOK PP FPC ST LO GLO QHI SSP MI FRM HA0 HA QVA VAHI.
    unfold VF_FRAME, VF_DEPTH, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_printf_core_common.zb_length fmt) as LZB. rewrite LZB in AB.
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
    do 6 zs. do 6 zs. do 14 zs.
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
    do 5 zs. do 4 zs.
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
            F (Z_to_bv 64 AddrU.f_fprintf) fc None m (seg_rom psegs)).

  Theorem fprintf_gen_proof : fprintf_gen_stmt.
  Proof using FLS FWE.
    unfold fprintf_gen_stmt. intros until canary. cbv zeta.
    intros -> -> SF BY HF P1 AOK PP FPC ST LO GLO QHI SSP MI FRM HA0 HA.
    unfold FPRINTF_DEPTH, VF_FRAME, GLOBALS_TOP, STATIC_SPLIT in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_printf_core_common.zb_length fmt) as LZB. rewrite LZB in AB. unfold zlength in *.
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
  ltac2:(KReplay.run1z_chk (kr_t_F_fprintf ()) [] "#&xtp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3p200g0000S10g001;S11g001^S12g002<S13Q!s%1g002aS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%|g003FQ!tt$42S1<!tk$!tc&=O1Q1;O2Q11Q12Q!td%>!s;$g004W!s>'!u-$?O1S1@O1pB1000fSg0059S1A!sS%5Wg0079g008^f5O1g00:9S1BQ1;fNg00:SS1CQ1:g00;9S1D!vK1<!s%'3!s+'3!s84<!u,&!s$CS1EO2O3g00;WS1FfYf7fNfMf5g00<mS1GQ1:fWO2O6g00=Wg00>YS1Hf8f6Q!sC%XO2O4g00?aS1If7g00@=S1J!sD&YO2S1Kg00@ZO2O2Q1Ig00B6S1Lf8O2g00CIS1M!sS&[!s8%eS1NQ!uk&!wB&O!s6$!uo+=O1S1PO1S1QO1S1RO1S1SO2S1T!sh$DBf<f9!s1$ESQ1Hf=!s2$FWf?!w2$GWS1UQ1:f_!s>$HJS1V!th%HeS1W!t\&_O2S1XO2Q1MQ1Xg00ICQ!z?%YO2!s_$IlS1ZQ1ZQ1A!tu%[g00JLS1\g00KQS1]!sC'fdO2S1^Q1Hg00L1S1_g00LQS1`Q1^g00MhS1afdO1Q1_f0g00OAS1bfdO1O5g00P[S1c!sr,g00Q;S1d!s5%@O4Q1_Q!t;-eO2S1eg00Q[S1fg00RbS1gfgfefdfcfbf^f]fTfSfRfQfPfO!x`$LfKfFfBfAfDg00T@S1h!sw+gf1O3f0OGi203ms'pB0120i212bs!s2$1pB00!~S$T]S1ig00U_S1jfbfaf`f_!t?$\f[fZfYfXfWfVfU!tO8JfIfHfGfFfEfDOOfCQ!{n$Q!{i6!s25!{i+!y0$k!{_@2S1lfBg00VaS1mQ1;O1S1nfAg00WCS1oQ1HO1O7O7S1pg00XLg00YZS1q!x1%Z_S1r!sJ$!w>$_!w9%sg00[efe!vV'Q!xU$\jfeQ!ws'1O3!sD'g00^7ffQ1Of0!sF'O4i223buf!vt$2fAO6Q1sQ!x3$_BS1t!x3MfCg00`bS1uQ1hQ1_!x3+I!x+'31p!s1$3!t1$tff!t#&a!ws$!wc7EfAf@fC!vW$aBS1vQ1_fff0O3!t2&!s2$OH!s}'iQ1j!sy&!xtZOOfDQ1lfCQ1nfBQ!w_+S1wg00a_Q1Hfef1!v~+AfeQ1fQ!vGQQ1uf1!v8/42!{J&4Q!t6$c:Q!xh$Q!xc&g00dBS1x!xk%Q1!xl$yO1S1zQ1`Q1eQ1afe!~+%1Q1b!s2%!}x,!x~,AO4O6S1{Q1z!u-$Vg00eJS1|!t%'!~4,gO2S1}O2S1~Q1~!sT$gfifgff!u`$`f_!vo8HfDfCfFQ!~,-i!wt%!t'/iO2S20f1O3!~G%!v$%!x6%S21!v=$4Q1xQ1~p-0f1g00fNS22Q1Bfh!t&/h!t&5hO2S23!y0$3fDO3i251ri261qn10112500020010126O2!tH-5Q1|Q1y!s%$!xBV!te/g!te'}!uZ%S24!x_,!u]%O2!x[%fj!xX$q!x['!wa$zQ!x\,!uP,fO2O2S25p-0f0Q!v+%g!tE:!uu%CO3!uk5!uc'{!uf1!#7XMQ!uE$G!uE7hD!|/1O4f0O:!uH&25!z4%Q!z/+23O2S26Q26!tR&jfh!yz&af`!}k8IfEfDfG!un/j!xt5jO2S27!wD'8!y{59!y{,26!y{$!vp&i!zz720!vp&E!vp7O2!uH-0O2S2:Q2:!y\&kfi!uJ&bfa!#477JfFfEfHfG!y\2k!uM5kO2S2;!|G+!yh0S2<f2f1O4!#D4$pB1120f0!w9-~Q21g00idS2=Q1~O!ux%22O2!sH&26Q29Q2=Q26O1f1!sC$!s>$:Q2<!s>$:O1f2O4f0!uh-7O2S2>Q2>!x2&lfj!uj&cfb!#6{7KfGfFfI!uc/l!uc5lO2S2?!#3+:@!t^$>O1f3!tv$g00jlS2A!tg-?O2S2BQ2B!wQ&nflfk!tk$efd!#8h7MfIfHfKfJ!wQ2n!tl5nO2S2C!wQ9!ti$BO1f5O4ei272H!#3o$7i282H1!s2$8!z?$2n210100!y`%!s/$00i292H!sq%9!s}%Q1~!|@+!x?,2>Q2@g00kHS2DQ2>f1O2!{;%BfjQ28fFO3!zZ0;O2S2EQ2E!v/&m!v,&h!~V$!#;o6LfHfGfJfI!v/2m!v/5mO2S2F!v/;DQ2Ef2O!z_8_!wt%!~{4CO2S2GQ2G!yo&pfnfm!x2$gff!#=t7OfKfJfM!tx/p!tx5p!tU$!yl8H!tx$GQ1c!tP%!|`%S2I!vx,n!y/72CQ2I!sy$J!w:1!tE-oO2S2JO2S2KQ2K!wI&qfo!uL&hfg!#@B7PfLfKfNfM!wI2q!uO5qO2S2L!~};M!uR$K!uR'Jf3f2O4!wY5!s+$3f0Q2;!}E0!z7-GQ!vH4Q1u!vI%N!vIFN!vI12KQ!tl4Q1u!tm9f0!vp,!yI4LO2S2OQ2O!yI&sfqfp!w%$jfi!#DE7RfNfMfP!tx/s!vx5sO2S2P!yL9!u/$O!u/'L!wm$!#B\+q!yY%O4S2Q!v8,q!x872LQ2Q!t0$M!v8%V!y^8rO2S2RO2S2SQ2S!u_&tfr!ua&kfj!#G$7SfOfNfQ!tG/t!u_5tO2S2T!u_>S!u_'R!u_2r!yf&4S2U!w|%Q1Bfr!t>/r!u_'RQ2U!t0$NO3!x+-PO2S2VQ2V!|'&ufs!uM&lfk!#IO7TfPfOfRfQ!|'2u!uP5uO2S2W!#4N=V!uP'P!uP2sf4f3O4!zK$!#;C2TO2S2XQ2X!wN&vft!u'&mfl!#KT7UfQfPfS!t|/v!t|5vO2S2Y!wN>X!t|'T!t|2tf5f4!t|&3!wK%!v982W!sh'W!sh2uf6f5!sh$3O3fQO3g00lP!uQMfRf6f5f1f0OJ!vI-YO2S2ZQ2Z!xL&xfvfu!sz$ofn!#ER'!sz/W!sr$UfT!xL2x!vN5x!#7z,!xI5Z!ua'Y!ua2vf7f6!vK&5O4e!sZ$7!s+$!#=7=!sF$9!t4-4i2:1b!s1$:!s]%i2;1li2<1sn2001123!sg%12;12<!ti%i2=1un0112=01010!#>W$=!tF'!s]1=!sW$>1a!sK$>f0O1i2?1e!#Ee$?0102011112>!sG$5O:O8Q1s!wC%ff!w:&h!#N~%c!w&$!#Ro6GfCfBfEfD!w:'_fh!#Tz&Q1t!#OjLfEQ!#Ta$if2!#Ta'!s2$f1OI!#>B6fj!tt&!#DpKfH!tt,l!xR%fl!#6o%!u$+!#@tO!u$$m!sq&m!#5%$S2[!u7+mQ2[!u85!s+$<f0fi!u8&!#IlU_fk!tE&k!#<:%!u9%f0i2@2H!#Uy$@!z3/!yQ-0!yQB!z0%>O:Q1\feQ1H!#[t$mifef1O2fAQ1tfe!}7+\f[!#Xv7Df@f?fBfAOFQ1wO7S2\ei2A1!#Yz$Ai2B2p!#`2$BQ1[Q1pQ2\!vF-Bg00o7fdf=f<O3g010R!#be$0Q1Ff0fC!wd$A!#dA%cO2S2]O6Q1\fg!u%'11lS2^fg!u+$C!#TUQOF!#[l%!#3s6!#[pKOOfFQ1lfEQ1nfD!#[l,2_O7i2C2DA!ud$Cfd!#3n&Q1Fg0133S2`f0O1fD!t<$B!u_&dO2S2aO6f4g014>S2bf1O1Q1VQ!#kk$\!#bv$g015JS2!v5$d!v]$6bS2!#a6$@O1S2fQ2!#Zs$17<S2gQ1HfF!t1&\O2S2hg018AS2iQ1@g018^S2jf2O1g019iS2kQ1@!t8$?Q1WO2S2lf0O3S2mO3O4!s~%:IS2nQ1A!s%$VQ1MQ1Wf0O2Q1Mf0!#df,9O1O1S2oO1S2pO2O2i2D1c!y/$DS2q!~o%!#i|$1:jS2rg01;JS2sg01;gS2tQ2tQ!t~$<DS2uQ1Af2O2S2vO2!t4$4O1O2S2wO1!s5$6O1S2xO2Q2uQ1@f0O2S2y!#Aw%MQ2vQ1Jg01=LQ2pO2S2z!sA$g01>US2{Q1I!t<$wQ2yO2fDO2Q1I!vU&fO2S2|Q2hO!#S'&IQ1L!s6$!s]$wQ1TO2!s$/i2E5slack!uc$EO2S2}Q1\Q20!{$%Q1`!s2$afiO1Q1_Q2bf2O1Q1bfiO1O5!#:;-i!#Y>'EO4S2~!sU$7!#?O%!#SlX!#7p%!#?5-!#jl%S30!|'&!#8-&!|/XOOfHQ1lfGQ1nfF!|'-31O7f0!{8&^Q2dO3Q2eQ!zs'Q!zn%IQ1XQ!z_$Q2jf5O1Q!z=+Q!z8%2qf5!yT'Q2rQ2s!x+$t!s_$!y@$5O2S32!y@033O1Q!y8%!y-,32Q!xy&Q!xt+33!xt%G!xt/iO2S34Q1X!xt1!#qe$IQ33!xt4!xk+35!u[6!#t]&`O2S36!ue,6!ue96!ue836!ue&6O2S37!ue18!ue77!ue68!ue%H!ue/jO2S39Q36!ue136!ue&8!ue:S3:!{P$F!{P-FQ1afm!{P+6!{P%m!{P3m!{P+IO4S3;!sU$C!#UM_!{P?<!{P&!#>V&!{XXOOfLQ1lfKQ1nfJ!{P/=!{P$!x`/L!vy&bO2S3>!x`,8!x`98!x`9>!x`&8O2S3?!x`1@!x`7?!x`6@!x`%J!x`/lO2Q3>!x]2>!x]&@!x]4S3A!uQ,MQ2]!uG,9O1Q!#9?$2l!#H^$O4S3B!uT09!uT82]!uT&9O2S3C!uT1D!uT+uQ1@f!s:$E!u^,C!u^6DQ3EO2fK!u^/mO2S3FQ2]!ua12]!ua&D!ua2S3G!{8$L!{8-LQ1afq!{8+:!{8%q!{83q!{8+MO4S3!se$2R!#T[_!{8?I!{8&!#\;&!{@XOOfPQ1lfOQ1nfN!{8/J!{8%!x_$O!vk&eO2!xf,;!xf/3!xf'K!xf0<!xf9|!xf&<O2S3L!xf1M!xf14O2S3N!xf,L!xf6MQ3NO2fN!xf/pO2Q2|!xc2|!xc&M!xc4O!u,0=O3S3P!u06!t&%gO2S3Q!u:&=O2S3R!u:1S!u:15O2S3T!u:,R!u:6SQ3TO2fO!u:/qO2Q3Q!u:13Q!u:&S!u:0S3U!zu$W!zu-WQ1afu!zu+>!zu%u!zu3u!zu+QO4S3V!#S;&!zu$!#T_K!#TZ/!zu?W!zu&!#[,&!z}XOOfTQ1lfSQ1nfR!zu/X!zu%!x8'?O3S3Y!x8639!x-&@O2S3Z!x-1[!x-18O2S3\!x-,Z!x-6[Q3\O2fR!x-/tO2Q39!x-29!x-&[!x-2]!z,<kO2S3^!t}&AO2S3_!t}1`!t}19O2S3aO2S3b!u$'_!u$6`Q3aO2fS!u$/uO2S3cQ3^!u'2^!u'&`!u'-S3dQ1\!#Z/-yO2S3e!z@,3eQ1afy!z@+B!z@%y!z@3y!z@+UO4S3fQ!#[-0!u0$!zL$|fzfyfxfw!yT$!yD7[!y6$Y!zL/|!zL?g!zL&w!{N+!zTVOOfXQ1lfWQ1nfV!zL/h!#G#$!z92F!x:&CO!#F1/!x41;!w&%i!x1&!sX%DO2S3j!x;5!yE/nO2S3kQ3j!y;1l!s~&<O2O2fV!xd/xO2Q3k!xa2k!xa&l!xa0m!t]0EO2S3n!t]$S3o!t`<oO2S3pQ3n!t`1q!t`&=!t`$W!t`/!y`$rQ3p!tc2p!tc&q!tc+S3s!zD2}O2S3t!zD-tQ1af}!zD+F!zD%}!zD3}!zD+YO4S3u!zD2~!zD'p+01Af~f}f|f{!yO$!y?7_!y1$]!zG-!s^%!zJ>v!zJ&{!{L+!zRVOOf\Q1lf[Q1nfZ!zJ/w!zJ%!x&'GO!#Lz$S3x!x#<rO2S3y!sW&H!zl1S3z!x-&@!x-$Z!x-/|O2S3{Q3y!x-2y!x-&z!x--|!tM<sO2S3}!tM&I!tM3~!tM&A!tM$[!tM/}O2Q3}!t,$40!tM-}!tM&~!tM&S41!yS1p+01BO2S42!yV,42Q1a!s?%!yY'J!yY$!s:&!y\0!s:$!y_+]O4S43!y_1p+01C!yb/E!s8$!s_$!y9$p+01@!xs$!xc7!#fD$a!yn2E!yn>44!yn%!s~%!zv'!yyVOOf`Q1lf_Q1nf^!yq-45!#<c$!x213c!x$&K!x$1!w}&C!w}$]!w}-!to$O2Q3c!wb%6!x$,!xE%vO2S47!sX%!t2%47!t2&L!t22!xN'8g01>oQ1Hfa!sk&wO2S49!#FE+M!#FE-EO3O3S4:fAO5S4;!tO'WQ49!tE+49g01@:S4<g01@ZS4=Q1@Q4:O2!tH%NQ!$J+%9O1S4>O2S4?!t[%@g01A:S4AfNO1Q1Bg01BXS4BQ!si%2jfN!si$4=Q1AfNO2O3S4Cg01C7S4DQ!sO,!u2'O!u2/GO3S4EO3O2Q4B!u0,!ul%zO2S4FO2S4G!u='FQ4<f0!t?%!to$i2F1n!yQ$Ff1g01CSS4H!tj,O!tj+@Q4E!uH%Ig01Cj!t\-!tO$6S4J!tO,3r!vY+3rQ4<Q4I!tC-S4KQ!uR0jfP!sE%!u:4{O2S4L!wN,L!ss$Hf0!sa'!v$'IO3S4MO2!wX&!t7%!uO&!sS%AfPO2S4Nf1O6S4OQ1VQ!v71Q4HQ4N!t#3HO3!s|2S4PfSp+01Gp+01F!~-+D!~38!}3XQ2cg01DIS4QQ2kg01EbS4Rg01G9fQO1Q1dQ4RO1O3S4SQ2b!s:$2t!z@$!$K:'4O1O1S4TO1S4UO1!|C&QO2S4VO2!#jh%Mf_g01HPS4WfeQ2cQ4QfWg01IdS4Xg01J>S4Yg01J^S4ZO2S4[Q1BQ!s9$K>S4\Q1HQ2cQ2jQ4QO1O3Q4ZO3dg01LGS4]!sR$!xT-QO1O2S4^!wV&!tZ$_O3Q1BQ1A!wH$^O1S4`!s1$_O1S4aO3S4bg01LnS4c!y7$A!s|%O1Q4<!s`%O1!t4$Bg01MS!ss+f1!sI$!{U$!t1$4Bf1f0O3g01N0!#pQ$O3i2G1y!y>$Gi2H1x!s1$HQ4^Q4`Q4X!sq$`O2Q4_Q4a!s7'aO2O<f2O4S4dQ4bQ4]!{a-!zq$e!{d'{!yo'!uh$RO2S4fg01NSS4g!v7%fJO2S4hO1S4iO2S4jO1S4kO2S4l!z/$S4m!#<>$!s{/2t!s~$fO1S4n!s4'!sj$o!#E3,2!zr-pg0!{%$eQ4m!sq01Af!#93$H!sn$!#M\$t!#lV%!sn$!sD%S4qQ4oO1S4rO2S4sO1S4tO2S4u!t2$g01O[!t,$eQ4Xp-0Q4eO2Q1B!s1%Q4eO3eO3Q4c!#mo&I!tI/!s4$Q1Ag01PAQ1I!wf&!#{r$G!w\'lQ4ug01P_S4v!sm'!s%-2t!sy0!s18!sJ$!x4$X!t=%QE!tH+QhQ2t!tH&4O2i2I1m!s]$!$#Q$FQ3{!x@$!xt$3{O2Q4kQ4tg01RLS4w!z]'!t,%<!z^$!tR84B!y`'!#74%!s>'jQ4sQ4v!{5%!su/g01S1!sz&4<Q2tg01SQQ4fQ4n!sr'nO2Q4iQ4rQ!tY%!se+4g!s`'qg01T4Q4hQ4o!s]'oO2O<OBO<OBQ4?!s%$!s?%?!x,$!s1%Q4?O3eO<O6f1O4S4xQ!yg$TXS4y!{,&KO2S4zO1S4{!#</&<Q4z!~Q%|Q!sN'Q2jfT!s;%}O1S4~!sS-}!s>$50!sS'AfUO2S51O1S52!sN,5!$X{$53Q1dg01U=S54O1Q1ZQ54O1g01UiS55!~w$g01VGS56!s3+eS57g01WIS58!s;'X4S59Q1_!#yp$XSS5:g01Y3S5;!wA%Y^S5<!vk$WO2S5=g01ZAS5>Q!s<&!$a=-!$ct-!s//8!$[=:S5?O2O4Q1uO7g01ZhQ!th&Q5:O2S5@g01[Jf0f2Q!#6|,\<f0f!~>$!#6o%\h!to%f1O3O4S5Ai2J4__ffpB212Ji2K8__varmap!s8$Ki2L5__wit!s5$L!v}&5?O2f0i2M7__arith!sD$Mi2N5cstr1!s5$Ni2O!s5$0!s5$Oi2P4cstr!s4$Pi2Q3AB!sA%Qi2R4LZS!s4%R!t3&2cO2e!#AC$]GS5!s-$mS5Cg01^SS5DO3Q4DQ5BQ5C!s+$Bp-0f0g01_9S5EQ22Q5En0112D0003!$0{,?Q2AQ5Df0O6Q5Eg01_VS5FQ5Ef0O2!tQ$A!#4{%5!#>9&2!#F1%Q4Q!#6-'d!wP$`5S5HQ4Q!w=/aMS5!#4X+aig01bG!#{d%g01bdf0Q!#{Q$!t6$DS5JQ4Q!#;^&O2Q4[g01cAS5K!#s85fQ3{!#Cp+R!#mL8R!#mL8{!#=w%R!#G<0S5L!#mI5!#:F%!#ND/5L!sH$S5Mfd!#Hp1GO2S5N!sY$!s[/5MQ1E!#Bz'1E!#?f&!$d$&4U!{L/OO2S5P!sk8JQ1JQ5N!sf13Q1=!s`%Q!si'RO2S5S!sM4!$e+'S5TO1S5UO2S5V!tg+5VQ5RO2!tH:!sv6Q!sv,WO1S5XO2S5Y!sv,Y!vn%!sv'IQ5L!#pK3!xq+ES5ZO2S5[Q22g01c\S5\Q2fQ5ZfIQ5K!xh&eQ4L!xh,QO1Q4M!}~%]!xk0QO3S5^!xn64LQ4a!xg1_!xg'4<!#7I%IO2O1S5`O2S5a!xy,4LO2S5b!x|1_Q!sN%cfc!x|2FO2S5d!s\&eO2S5f!vs-c!y&+5P!sJ&gO2S5h!sJ1!xa%d!w`$S5iQ!w{%j!w',j!w{%!sh%kO2S5l!sh35iQ!wb%m!s],m!ui&!s]$nO2S5o!sW$_!wh$S5pO2S5qO2S5rO2S5sO2S5tO2S5uO2S5vO2S5wfEQ5KQ5^Q5vfA!s1$aQ5uf=!s1$bQ5tQ!#C}%xQ4pQ4{Q4|Q4~Q50Q52Q53p-0Q1AQ1dQ!#:51d6S5xQ1Af!we$yQ!#:5+dTS5z!#8F+!#:'%Q5:g01e8S5{!sB7Q57!s=9;Q1A!#:9,3!s%N!}i/!s$9S5|O2Q5>g01e\S5}!t4$4O2S5~!#:c%S60g01f?S61!tn7f3O6O7S62Q1mQ1_O1!u>B=g01fcS63Q!t0+O8Q5@Q5A!#:y$!#:m$!#:d$i2S4__x!#De$Si2T4__p!s4%T!w^'!|J$5|f0O2S64!wS$65!$4S%1O2!$:#,S!s+$T!#fM%!#]<+p!#[y%66!|j'AfW!|j$6!$'$06!$%{$S69Q66f:O3!#<<$!#<3$S6:!#<,$!#;}$!#;v$!#;n%5KQ5fQ5s!z$Ag01gJS6;Q1OQ1SO2S6<!~1&1OO2S6=Q!#SR%SO2!s?'T!uX-000S6>!sK'!sY$?!#4U$h2S6@!s}%f1O3!#\E$i2U2H!$E/$US6AQ!sS$!sd'!s~/!sF$Bg01hVS6C!#oB1p!#^K%!vX+X!#Y<&!#j3+S6D!}~$S6E!t-&6!$6o&W!s?&F!s4'r!t-6E!t-/Z!t-7G!sm$!v&3HQ!vk%4>O2S6IQ!v`+4>!v`+4?!s\3J!v$&!vP%4>!vP,!vJ'K!vJ0!sh0!sF$Lg01iG!u?,5d!u5,[!u55!uy&Mg01ih!#Hr%2xQ1WO3S6!#\V$!s9$!su+N!su,\!v+7O!#Jp$jAQ2xg01j^S6PQ6O!vB&Q2r!s3'S6QO2O3!up'Rg01k;!sC,S!vB&2xO!#g%'!wi:H!wi/]!tc7T!s{&U!wA%6U!wy0S6Vg01kbQ!sN+WQ1M!u}&!#@v&2x!tK9I!tK/^!tK7X!s{&!#>5%6Y!s}$!tK,Zg01lIQ!sN+[Q6N!w=&6P!t@6J!t@/_!t@7\!vT&W!v},]g01loQ!sA&S6^!t3,!uM8K!t3/`!t37_!t3%6_!t3,`Q2Ag01mUQ!sD&S6aeS6bQ6aQ1!#Si1!#:q3naS6c!uk$!s+$!#:}$4O2f2Q!#N@%O4S6df1!sG05O2S6ef3!sJ,O4!#;T&Q!#;O;o?S6f!#;OSg01ocS6g!ts$!s+-5~Q!#:[%3!#7T'hO3!#;~,!vS%3S6i!sP'<!s;-jQ5>!s>'!uF$k!#:;%!#:mA!sX%=O2!sf$!#:p'7S6l!#;W'6l!#;$<!#:x&V4__x!#E9$Vi2W4__x3!s4$Wi2X4__x4!s4$Xi2Y4__x5!s4$Y!x=1A!#l-1f0f!yH0S6mf2O2f3!{k$f4f0!~m%!s[11f!#K806nf3O2S6of4!s^%5f1!#6i/!#<G&V!s+$W!s+$X!s+$Yf0!{4,WO2S6pft!#F>+Z!{'%q!{K,b!s8%r!s\,MO2S6sfFO6!#<Z$!#sm7p+01LO2S6!t'+Afa!|>3!tF,Y!sA%S6ufsO!#G30VO2S6vQ6tO2O2ei2Z2H4!tG$Zi2[2H!#>/$[!s+$7!s+$8!s+$9!s+$AS6wi2\7__sat1!#QW$\i2]!s7&!sc%]i2^!s7&!t$%^i2_!s7&5!s7$_i2`!s7&!uk%`!s+$N!s+$!#?D:hQ5r!#FFC!#FI8Q!#F:+!}d:Q!#Cd,!}j:!#DK94O6S6x!|RA!}w&!}_%EO2!s1&5OO2O3!|e2!|WC!#DI$i2a4__p!|]%a!uo,65Q2{f3Q1IQ5P!{+:T!s+$a!#DS'68!yO,O!yj'EO2Q!#D3&!x4%!#D3'y!wm@lQ5q!wmAQ6<Q6>Q6AQ6BQ6EQ6HQ6IQ6JQ6KQ6LQ6MQ6RQ6SQ6VQ6WQ6ZQ6[Q6]Q6^Q6`Q!#8572kQ54g020Fg0212S6zQ1Ag021[S6{Q!#b/%gQ4gg022DS6|O1O1S6}!ua$!sS$Q!sN%6}O2Q!sY+!sN$2O3O3g022cO2!yn'O3S6~!ys+!#9F%!#9&,!#8s$f3Q6eO4O4S70!z=C!#7%E4TO2S71Q5>g023OS72!tE$k!#MO85T!#Lp,73O2S74!#Z8$uO7S75!#L:+!{v:!#:WTQ!#9Y$71!#9NG6k!#9F276!}9C!tLG!v4$!v:25RO2S77O3S78!s9'UO2O3S79!t{I!}w$79Q77!}g6!}iHV!#;2$!#;&$!#:z81If4Q1Jf3Q73O2O2S7:!#8[%6of5!#:q&!~3$S7;!#:t2!#;<%!#8[&f4O2S7<!#W_$f5!uz&=!#W^$7!$Ls%2tQ7>!sA$f2!#J{2!#;>BftQ6pQ6qQ6rQ6sflfFO7S7?!#32$!u-'u!#Y/%6v!tO&@!tO&A!tO,!wf%!#:0&!sf$Z!s+$!#9|<7B!s/$\!s+$]!s+$^!s+$_!s+$!#9EFoQ5p!#4V~!#4V6!#3;,!~qE!}ZE!|?o!{~+X!{~%C!{~OC!sc&2x!#:o7!|-k7:Q!{]+!{@%7=!#_7$7D!ye,!#T7$!{6SQ!zx87@!t-&!#g\+7E!#KX%!zmOF!s/$!zm[!#`KG!#A'4!#L/-2O2f1!#LP,7G!#:0C!#`Q8!#@yCi!#:?$42S7HQ!#A++OO2S7IQ12Q1!$+6$7J!#:''KO7!{/+7K!yDNT!us-Vf!#RV$m!#iP%!s3$n!#[,2!xn/!#^e%5|Q66O2Q67!#@|67L!w];O4!s$1Q1VQ!#is$!#if;V!#K=/7!$U\1IO2S7!$U\%!#iS17MQ7NO2S7OfcO2Q5eO!#m,,7O!#E'%g!s<25jO2Q5k!s<3mO2Q5n!v@%7M!#lw7S7PeO4Q2AO4g024US7QQ1E!#iZ$fefcQ5dQ5mQ2kQ1;f{!s-&z!s-&y!s-&x!s-&w!s-&vQ1d!%U:$7RO3!s$,Q4SO9S7Seg025kfQ!#7<A1!#IUV!#B>@~Q63!#5_%!#{g5!s%m4TO1!s$[S7T!#JW'2pO2!#CS,U!|L,U!|LC!uT$Mf0Q1JQ7T!$s?$7!zV$Mf1Q7V!|<1f0Q67f?O2!{z1W!{z;Q1MQ4V!$HA$7XeO2Q4XQ1ZQ1]!s%-AQ1AO2!s'2S7Y!$85$7Y!|'%Zf\!xwF!xz5!#50E!xzB!#;['6hQ!#G[/[!w-,[!#4THS7\!tu'I!w:$f1!#Cb%Q1If1Q1Jf2!s7&!#4S4S7]f0Q6tfifa!#kO17^!wH<!|Kv60!#?N+0!uoCS7_!vZ$4!#6Z$!#n_2S7`f0fif`!yj3a!uH~!uH4!~mG!#:>+b!xf,b!uuEc!|q,T!|f'!#9|2S7d!xI%_!u}3e!u}<5Kg027PS7fQ1Hfeg028VS7gQ2kg029eS7hg02:jS7i!%&5&2;oS7jO2!|g&h!#<f$kO4S7lQ!sm&Q7jQ2kQ7hQ7ifb!sP/O4S7mg02=@S7nQ7lQ7mfXO3g02=[S7o!s8,O4S7pfWfVQ!$,z$1!#wi<2o!#5,4qO1S7rQ2cO2dQ!$-d-!#^#&!$-g$!#^$&!t$:5W!#616sO2dOl!$R]4IO2S7!$Y5,7t!$R]%IO!$R]&QO!$R]&I!$R]5I!$R]'dO4S7!$Y>1!#j^&!$R]'L!s8$!s_$p+01Hp!$Gs&!$Gd$!$GN7jfffe!%`e/!sp$!$Rc=7v!$Rc+!$HytOOfgQ1lffQ1nfe!$Rx,7wO7ei2b2A!#NT$b!s+%i2c3LZS!s3$c!s9'd2G!$4?$di2e2DJ!s2$e!%?8'110!%?85Ai2f3LEN!s3$f!%7r'!sS<g3SLK!s3$g!sSEh2HF!s2$h!sREi2BY!s2$i!u$C!s+$E!sx712H!sx-j3Ha!#~+$j!tM=O2Q1\fh!zm&2^fhQ2`f1O1O2fD!%@LQOFS7x!$_j%!%/5]fHOOfGQ1lfFQ1nfE!x}/yO7!%D^$Ci2k5argv!ue%kf0!#7K$1AO!%8H$2>6S7z!%8H/!%8>&2?AS7{!%8>92@SS7|O2S7}O3Q!%3OA7{!%3O02~Q30Q!%1,1!so$!%-S'!%'wA7{!%'w03;Q3<Q!%%U+!%#,$3BQ!$|UA7{!$|U03HQ3IQ!$z3%3KQ!$wW$3PQ!$uNA7{!$uN03VQ3WQ!$s+%3YQ!$q,$3bQ!$o3$!$n|;7{!$n|03fQ3gQ!$lN%3iQ!$j7$3oQ!$h]$!$hN;7{!$hN03uQ3vQ!$er%3xQ!$d<$40Q!$bx$!$bf>7{!$bf343Q44Q!$_u%46Q48Q4;Q4@Q!$\a%4CQ4JQ4KQ4OQ!$W_~!$W_%7|g02B1S7~Q4SQ7{!$WA45O1S80O1O1Q!$W/0Q4WfeQ7|Q7~fW!$BS'Q!$Vc$7|Q2jQ7~!$Vc+!#A?0!$J|,SO1O2S81O1S8!$'9'<Q81!s>%3!sS+fLO2S84O1S85!sN-!#QE$86!#B0&!#B,2!#V4$!#B2+!$4l@Q!$JE/!$J64!$JQ47O1S87!#=J%8!$JV5S89!$JP'!#B]:!uF&89O2f0!#B2-!#B/;!sW%7|O2e!#?^+7!%'=%Q7~O!$GD,Q5HQ7~!wj,!$G:$5JQ7~!$Fj/Q5KQ5[Q22Q!$A'05]Q!$<UR82Q83Q85Q86Q!$67R!sb/!#cR5!#cL-CQ!$2y%S8:!v1&6GO2Q!$3v'6Q!$2]18;Q6w!tL$!#eV^!#wu3!uf0!#sjQ!ufM8:Q8;Q!#gfv!tRT!#aKl!tI/!#]GM!#['+Q7SeS8<g02CP!#Yw1!t&0!#UO<7XeS8=O2Q!#Tg3!sg0!#Qn;S8>!s\=!#P&;S8?!s\=!#Ma;S8@Q!#Kx/7r!~e$d!~e0!#KE'!~h$1O2Q!#Jm,!#J[>!#8R%!#J[-7uQ7vQ7wO!tc&b!s+-!#GB%!#G<$!#G6H!#G/H!#G$H!#FzH!#Ftn!#FmU7z!#Fm'7xQ!#E8/l4path!s4$l!#E74E;S8A!#E78FFS8B!#E7:GWS8CO2S8D!#E7D8B!#E7E!so$!#E7J8B!#E7h8B!#E7h8B!#E7h8B!#E7h8B!#E7k8B!#E7~!#E7f8Cg02I4S8EQ4SQ8B!#E7,5Q!#E&98CQ8E!#E&48CQ2jQ8E!#E&9!#:`4!#D9o!#D&1!s%%<Q!#Cw8F!#CwKF!#CwQ8C!#Cw/8C!#Cw%8E!#Cw28E!#Cw58E!#Cw08<g02JRfQQ!#;E+8>Q8?Q!#9\58C!#9\/8C!#9\+!tM$!#9\M!xw&!#9\~!#9\~!#9\~!#9\Z8A!#9\9!#9T-Fg02L<S8GfBfYfXf@Q3>O6Q5FQ1\ff!su,fQ8GO2fBQ!&HbPOFS8H!#Z>%!%kR]fFOOfEQ1lfDQ1nfC!#Z>,8IO7f0O!$>9$C!uG%MGS8J!uG0f2g02NRS8K!#;e+Z!#;e'O`S8LO2S8M!%$['2rQ1K!%27,8!#Pc$N!#f5@!s%%7q!~a5!~e%OO3Q1\Q1}!{o,1}Q1afg!{l&KQ1bfg!{e$!%@5,g!#eu'CO4!wW$!&8,$!&A?Z!#eK<Q2_!#=~,\Q!v012hQ!ux$!u>%UQ1:!%7s$!%1j0]O2S8PO2Q1MQ8PQ!&W@$f6!%_i\!xx/Q8Lg02Q:S8QQ2kQ4Rg02RUQ8OO!%/|-8R!vi$!#T_&!#WU$O1fF!zX$2fBQ4WfHQ8LQ8Qf:!#9N3LQ2jQ8!%/7,!#VCy<!yP1!s8'!#V;&!yX7S!#9?KS!#9?+!s9'L!#8y0L!#8y&QO2O2S8T!#8|/Q!#8|6Q!#Uu31V!xn,8O!xd&O!y>$O2S8U!|^-!y4$^O2!y[,S8VO2Q22Q5KQ8UQ8V!w/E!$jiV!wF-8OO2S8W!$7uG8WQ63Q!$1n$7IQ1>!#|''!wD>8U!w<'!&G@$AO4Q!$,E$!$>9$!u|%hO2S8X!$>C$8YQ5UO2Q5RfHfFQ8XQ1JQ8YQ5XO2!$,B%^!s-&]!s-&\!s-&[!s-&Z!s-&YQ!$,b18RO9eg02SlQ7Zf?Q7\Q7]f0Q34fGf?!#|u&Q7_Q7`f0fGf>!#wh&Q7cQ7d!sQ%=!s;+5K!#vh%HQ7gQ7kO4S8Z!s9,!#v{,EO!#v{08[Q7nQ8ZQ8[f;O3Q7o!s3,O4f:f9!#?>,L!#?>+8T!#?%&i2m2R!tW%mi2n2HupB012n!#;aH!#:j0JO2fBQ8HQ8I!#;]'!#92$USS8\!#;SD\!sg/!#9v2V^S8]!sjE]!sj9i2o1dn0112o01071112k1112l!s'$01!s$%f:O1i2p2FG!v0$pi2q2BR!s2$qQ1\fc!t9,cfbO2f?Q1tfc!#6t'ZfY!#<X7Bf>f=f@f?!&%|'!#=HYfEfDfCOOfBQ1lfAQ1nf@!#=N+O7ei2r2Rq!u$$ri2s3FRM!uw$si2t2M!%6q$ti2u3SSP!s3$ui2v3QH!s@%vi2w3GLO!s3$wi2x2!s2&xi2y2ST!s2$y!vp'z3Ha!#;/$zi2{2S!#uz${i2|3FL!$-\$|i2}3FWE!s3$}i2~6canar!si%~i302lopB0130i312st!s2$!#uC$Ii322fc!s8$2i331!t,$33i342t6!s2$4i352t5!s2$5i362t4!s2$6i372t3!s2$7i383s1!sz$38i393s1!u'$39i3:2s9!s2$:i3;2s8!s2$;i3<2s7!s2$<i3=2s!t<%=i3>2s!t<%>i3?2s!t<%?i3@2s!t<%@i3A2s!z2$3Ai3B2a!sn%Bi3C2a!sn%Ci3D2a!sn%Di3E2a!sn%Ei3F2a!sn%Fi3G2a!sn%Gi3H2!#xP$3Hi3I2!w;%3Ii3J2s!s>%Ji3K2s!s>%Ki3L2t!sb%Li3M2t!sJ%Mi3N2t!sJ%Ni3O2tp!s2$Oi3P2g!s2%Pi3Q2s!s2%Qi3R2ra!s2$RpB012og02Wif0O1ei3S2S!wu%So").
Qed.
