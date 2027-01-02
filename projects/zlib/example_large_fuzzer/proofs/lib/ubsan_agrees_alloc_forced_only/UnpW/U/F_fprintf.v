(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import SFModel. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import SysStep Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad PrintfModel PrintfFormats Stdio Driver.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U Require Import Printf_lib F_memset F_memcpy F_fwritex F_pop_arg. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Printf_mlib. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U Require Import F_printf_iface F_printf_core F_printf_snsink F_towrite F_vfprintf F_vsnprintf. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Printf_pieces. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U Require Import Printf_stdio_iface F_vfprintf_stdout.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U Require Import Printf_bridge.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fprintf () := KReplay.lz_vm "#$f?I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6Driver8diag_msg00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z00C:!wIrUnpW1UBPrintf_stdio_ifaceCfwritex_stderr_stmt!tL~!tL2F!s2%!tQ$_flush!tO~U;S!tH,<!uf&wfile!wu25Logic2eq00C!zc@7Z_to_bv!zf>Z02!vm~!vm29!|l$args!u-A;bv_unsignedC!~Lr3Lib5Frame3stk!urx!t1$Image5usegsC56Stdlib6ZArith6BinInt1Z2le!sB<3sub!w`~!w`2=FPRINTF_DEPTH!tFz6Layout;GLOBALS_TOP!v9>t!v9=pow!tq~out9ssp_cells!z=w3Mem7mem_inv!t-w2FP4frm!~{BD!|s-_in_rang!#3p83and!#;3?Z01!t:A:bv_modulus!#9q;4list!#9o-5Lists7ListDef6Forall00C!#>=wPrelim7zlength!}/~!}/27OUT_MAX!uLx5Monad5implM!w>=prod!w>/!sF3unit!w=u1U=!v+&pieces5outsk!w?~!w?2:OUT!#?;%!tCz!uV'bridge<FLUSH!t@&K!wSA1K!|3A1I!#D?9?!s<2>Riscv!sE+=machine_state!#CM{9F_fp!ur$Dv!s/&!#CE&postC!uS;3sn!#>,w6MState2MS!#?3}mkRK!#G|B2!tNs6Common8PropExec7seg_rom!u^xITree?impl_epost_monoI!t8wNodes4node!#3~t!t/,7at_node!#6y~mbi!{:u!t/%Stdio=!|f'ieces!t7~<!#Lx,v!#7L~!#7L0A!#3F&diag_postK!#:F@1!#3d<fst!#88~!#88'!wZ'!s4%!}A}9!}A$!};$:!t2{3Exc3exc!}>z!t2$5epost!#EP74Tru!#:F|!#=71!vm$tforall!t@~!t@,Boutsk!#VV%leavesK!x8~!x8&!#?C2!w0/1!tN~!tN'2!#?\~!v}$?vf_to!#39+!#5m}>!~J&!tH&!uQ~!uQ%!#5f'gen_proo!tA~!tA&@!tA/stm!vmy!#eV%6s!w}$K!t1~!#fa+1!#;v~!#=$$_usage!wjz:!#3T%lib;A_FMT!t<%!#ad9x!#7jx3Mem8bytes_a!#IQ=app!u|~!u|&2zb!#MPA2!#\C;6modulo!#\c<opp!sC=add!w=9or!#Y0-!#Wy82!|`y!#Wy$3strK4!u-&7Strings6!s-%6s!s,$02!sG45Ascii5ascii!#QE>bool!sFD2!tNC1C!sG'9micromega;ZifyClasses;rew_iff_rev!x/=of_na!#DN<3nat!#p~-!sE7!tWC5mkrelC!xX78!tn%fl!siEappI!tU@0!#=972eq01!uu<>pow_pos_nonneg!sN<:pow!sJC7div_mod!u_83no!#eq=mul!sC=di!x,==mod!u6$bound!v><:comparison!vE4!sL92!#5Lv9LiaTuning9zify_doneI!xg5:ZM!xr,!uf$!tN$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01K!t8L!sQ77EnvRing5PExpr!stF3Op203!spE7!uM<8B!t_&C!wv@CZ!sT$Checker_s!zT@!#5>$0!sxA=!sx0C!xR<4find!#<8;6!#hp$!yW@2!y9F8!vbE2!wTI5!#5f8eq_ind_r!sD23Nat3add!uv+!#;Z$4List:!uR%_app!#;zB1!#@Zz>!#@Z&!#47$!#@Cy?F_!#dG&nsink9zb_!#n9%!vk76!vk%!#>fw!#QJ%Formats9!#Du+!t;w;!t;%Model4parg00K!t6~!t6-1!x8z;F_vsn!x;%<fmt_!#G2'!t>w!$#A+:ro!t9&b!#?XA7!#At%!yp87iff_sym!#=-24Znat5Nat2Z7inj!sf%!t5@9and_morph!sOB!{3$!suD6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!uU+5!uT$8PeanoNa!#4<+!uuB!sIA8inj_succ!sJ>9i!#By'!t~59SatDivModCZ_mod!sP&!s,&!#@uG3!#KF75False00!xj89!sC$_i!#5<{!#VC+>!#_=$!$#K$!zp-!#8K,7!sI%b!#;@;4andb!#E3<le!sC?tb!#Gz73and!#^P92ex!#?v7!#<U+3!#<UE6!#<UD!smG!sJ7!#E3:!#=MD5Psatz!tj8!sO82!tLN!#ClE4!z,z>!#<C'!$&9$args_ok!#;|r!$$H2Cp!s4/!#[8%!#:s~odel7IN!$+fw3Lib4Step8rw!$4p%!wsy!$6$%7got_ssp!#y>wCells4cell!#?Mt!t/31!vF~!$9H&guar!#TC85proj1!sA=2!#e$~!#e$+2!#e$}B!|n&cannot_open!#b0~!#b0$A!#e-$!tB/!#HR~!#HR$?!tA~!#4o6I!#4o0!tH-!yL~!yL-3!yL~A!uK&read_error!yK~!yK&@!yK%!tA-!yJ~!yJ&>!t@~!yI6H!yI1!tG,!yH~!yH-4!t5~!t5-5!zW~>!vY&too_big!zT~!zT&=!zT%!t>'!zQ~!zQ&;!t=-!#U;~!#U;,4!#GqE5!|&~!|&$E!|&1!ux~!zp56!t5~!t5-7!zmz!$7hCstmt".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
(* [comment removed for export] *)
Local Ltac clear_big := repeat match goal with
  | H : rw_cells _ _ _ _ |- _ => clear H
  | H : ro_cells _ _ _ _ |- _ => clear H
  | H : bytes_at _ _ _ _ |- _ => clear H
  | H : u8arr _ _ _ _ |- _ => clear H
  | H : u32arr _ _ _ _ |- _ => clear H
  | H : u64arr _ _ _ _ |- _ => clear H
  | H : u8ro _ _ _ _ |- _ => clear H
  | H : stk _ _ _ _ |- _ => clear H
  | H : munch _ _ _ |- _ => clear H
  | H : wmono _ _ _ |- _ => clear H
  | H : mem_inv _ _ |- _ => clear H
  end.
Local Ltac tslia ::= first [ exact I | clear_big; first [ tlia | split; [ tlia | exact I ] ] ].
Open Scope Z_scope.
Open Scope mspec_scope.

(* [comment removed for export] *)
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac lia ::= clear_big; lia3.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac fix_ret := lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.
Ltac ienter := lazymatch goal with |- Monad.implM _ _ _ _ _ => unfold Monad.implM; apply impl_from_evt | |- ITree.impl _ _ _ _ _ => apply impl_from_evt | _ => idtac end.
Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
               lazymatch goal with |- ITree.impl _ _ (?c ?s) (epost (fun p => ?Q (fst p) (snd p))) ?ms => change (Monad.implM usegs c s Q ms) | _ => idtac end.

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
               Ft (ret_pc ra) fc' None m' (seg_rom usegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk usegs m' lo (bv_unsigned sp)
      /\ stderr_wfile0 m'          (* [comment removed for export] *)
      /\ ssp_cells m' canary.

  Definition vfprintf_stderr_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (A VA : Z) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
           (lo : Z) (canary : word),
      let q := bv_unsigned sp in
      a0 = Z_to_bv 64 RSTDERR -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
      stderr_wfile m ->
      bytes_at usegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
      va_area m VA slots -> args_ok RSTDERR (q - 352) 80 m lo q (q - VF_FRAME) slots args ->
      printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
      stk usegs m lo q -> (lo <= q - VF_DEPTH) -> (GLOBALS_TOP <= lo) -> (q < 2^63) ->
      ssp_cells m canary -> mem_inv usegs m -> frm0 fc ->
      (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
      (q <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
      Monad.implM usegs (outsk OUT_stderr ps (FLUSH_stderr (St:=St))) ([], st)
        (fun _ bs ms' => vfprintf_stderr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m (snd bs) ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 0x25eb4) fc None m (seg_rom usegs)).

  Theorem vfprintf_stderr_proof : vfprintf_stderr_stmt.
  Proof using FLS FWE.
    unfold vfprintf_stderr_stmt. intros until canary. cbv zeta.
    intros -> -> -> SF BY HF P1 VAA AOK PP FPC ST LO GLO QHI SSP MI FRM HA0 HA QVA VAHI.
    unfold VF_FRAME, VF_DEPTH, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (zb_length fmt) as LZB. rewrite LZB in AB.
    pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z m) as MU. pose proof (wmono_refl usegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z m) as MU1.
    destruct SF as (flags & mode & e & wend & tail & FC & FL40). unfold file_cells in FC.
    (* [comment removed for export] *)
    apply (printf_model_outs usegs OUT_stderr (OUTFP_stderr (St:=St)) fmt args ps r (fun _ => FLUSH_stderr) _ _ _ PP).
    match goal with |- Monad.implM _ _ _ ?Q _ => set (QQ := Q) end.
    ienter.
    carve_frame 368%nat ST.
    (* [comment removed for export] *)
    apply (rw_cells_split_CB usegs _ _ [] 368 junk [] [8; 8; 248; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
    do 12 zs. do 14 zs.
    (* [comment removed for export] *)
    pose proof printf_core1_proof as PC1. unfold printf_core1_stmt in PC1.
    eapply evt_cut.
    { eapply PC1; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength;
        [ exact BY | exact HF | exact P1 | reflexivity | exact ST | lia | lia | lia
        | unfold ssp_cells, got_ssp, ssp_guard; split; [exact SSP1 | exact SSP2] | assumption | lia | lia | lia ]. }
    cbv beta. intros ms' P. clear PC1. unfold printf_core1_post in P.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m' & -> & MUc & WMc & MIc & STc & SSPc).
    rewrite !unsigned_lit in MUc, STc by lia.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m' MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.
    clear SSP1 SSP2. destruct SSPc as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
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
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m'' MUc WMc; clear MUc WMc; try clear MIc end.
    fix_ret.
    zs. if_lit. do 6 zs.
    set (B := bv_unsigned sp + -352) in *.
    (* [comment removed for export] *)
    match goal with H : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _ |- _ => rename H into FRv end.
    apply (rw_cells_split_CB usegs _ _ [_; _] 248 _ _ [80; 168]%nat) in FRv; [|reflexivity]. cbn [app mk_CB_cells] in FRv.
    apply (proj1 (rw_cells_app usegs _ _ [_] _)) in FRv. destruct FRv as [APC FRv]. cbn [cells_size csize Nat.add app] in FRv.
    apply (proj1 (rw_cells_app usegs _ _ [_] _)) in FRv. destruct FRv as [AP2 FRv]. cbn [cells_size csize Nat.add app] in FRv.
    apply (proj1 (rw_cells_app usegs _ _ [_] _)) in FRv. destruct FRv as [BUFc FRv]. cbn [cells_size csize Nat.add app] in FRv.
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
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m3 MUc WMc; clear MUc WMc end.
    ienter. fix_ret.
    pose proof SNK3 as SNK3'. destruct SNK3' as (flags2 & mode2 & tail2 & rest2 & FC3 & FL32 & FL8 & BUF3 & LEN3 & BHI3 & BLO3). cbn [fst] in FC3, BUF3, LEN3.
    unfold file_cells in FC3.
    clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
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
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m4 MUc WMc; clear MUc WMc end.
    apply impl_ret_intro. cbn [snd]. fix_ret.
    cbn [fst snd] in SNK4 |- *. clear SNK3 FL.
    destruct SNK4 as (flags4 & mode4 & tail4 & rest4 & FC4 & FL32' & FL8' & BUF4 & LEN4 & _ & _). cbn [fst snd] in FC4, BUF4, LEN4.
    unfold file_cells in FC4. change (zlength (@nil Z)) with 0 in FC4. rewrite Z.add_0_r in FC4.
    clear SSP1 SSP2. destruct SSP4 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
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
      assert (FALL : rw_cells usegs mm (bv_unsigned sp + -368) ([C8 apv] ++ [C8 (Z_to_bv 64 VA)] ++ [CB 80 bb] ++ rest));
      [ apply (proj2 (rw_cells_app usegs _ _ _ _)); split; [exact A1|];
        apply (proj2 (rw_cells_app usegs _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact A2 | lia] |];
        apply (proj2 (rw_cells_app usegs _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact BU | subst B; lia] |];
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
      split; [unfold file_cells; exact FC4|]. split; [| split; [left; reflexivity| lia]].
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
      bytes_at usegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
      args_ok RSTDERR (q - 80 - 352) 80 m lo q (q - 80 - VF_FRAME) [a2; a3; a4; a5; a6; a7] args ->
      printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
      stk usegs m lo q -> (lo <= q - FPRINTF_DEPTH) -> (GLOBALS_TOP <= lo) -> (q < 2^63) ->
      ssp_cells m canary -> mem_inv usegs m -> frm0 fc ->
      (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
      Monad.implM usegs (outsk OUT_stderr ps (FLUSH_stderr (St:=St))) ([], st)
        (fun _ bs ms' => vfprintf_stderr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m (snd bs) ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 0x257c4) fc None m (seg_rom usegs)).

  Theorem fprintf_gen_proof : fprintf_gen_stmt.
  Proof using FLS FWE.
    unfold fprintf_gen_stmt. intros until canary. cbv zeta.
    intros -> -> SF BY HF P1 AOK PP FPC ST LO GLO QHI SSP MI FRM HA0 HA.
    unfold FPRINTF_DEPTH, VF_FRAME, GLOBALS_TOP, STATIC_SPLIT in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (zb_length fmt) as LZB. rewrite LZB in AB. unfold zlength in *.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z m) as MU. pose proof (wmono_refl usegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp)]%Z m) as MU1.
    destruct SF as (flags & mode & e & wend & tail & FC & FL40). unfold file_cells in FC.
    match goal with |- Monad.implM _ _ _ ?Q _ => set (QQ := Q) end.
    ienter.
    carve_frame 80%nat ST.
    do 17 zs.
    apply (proj1 (rw_cells_app usegs _ _ [_;_;_;_] _)) in FR. destruct FR as [FR VAC]. cbn [cells_size csize Nat.add app] in VAC.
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
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m3 MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.
    clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    
    (* [comment removed for export] *)
    zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
    zs. zs. zs. zs.
    lazymatch goal with FR : rw_cells _ ?mm (bv_unsigned sp + -80)%Z ?hd, VAC : rw_cells _ ?mm (bv_unsigned sp + -48)%Z ?rest |- _ =>
      assert (FALL : rw_cells usegs mm (bv_unsigned sp + -80) (hd ++ rest));
      [ apply (proj2 (rw_cells_app usegs _ _ _ _)); split; [exact FR|]; cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact VAC | lia]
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
  apply stderr_wfile0_wfile in SF. repeat (split; [assumption|]). exact Est.
Qed.

Theorem fprintf_diag_proof : forall St : Type, @fprintf_diag_stmt St.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_F_fprintf ()) [] "#+W=p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3p200g0000S10g001WS11g002:S12g002XS13Q!s%1g003=S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%|g003bQ!tt$4NS1<!tk$!tc&=O1Q1;O2Q11Q12Q!td%>!s;$g0053!s>'!u-$?O1S1@O1pB1000fSg005US1A!sS%63g0081g00:2f5O1g00;bS1BQ1;fNg00<<S1CQ1:g00<bS1D!vH-<!s27<!s+1=O1S1EO1S1FO1!s$=S1GO2O3g00=@S1HfYf7fNfMf5g00?4S1IQ1:fWO2O6g00?^g00A<S1Jf8f6Q!sC%XO2O4g00BaS1Kf7g00C=S1L!sD&YO2S1Mg00CZO2O2Q1Kg00ERS1Nf8O2g00G<S1O!sS&[O2S1Pg00GXS1QQ!uj&!wA&R!s6$<!s%1!sB&S!uC'TO1S1UO2S1V!t+$H5f<f9!s1$I]Q1Jf=!s2$K=f?!w8$LYS1WQ1:f_!s>$MLS1X!tr%MgS1Y!tf&_O2S1ZO2Q1OQ1Zg00NEQ!zE%[O2!s_$NnS1\Q1\Q1A!tW%]g00ONS1^!s;'!s-,Kg00OoS1_Q1Af0!se$QSS1`O2i201ppB0120S1af0O3S1bg00SES1cg00TfS1d!so'feO2S1eQ1Jg00UFS1fg00UfS1gQ1eg00WLS1hfeO1Q1ff1g00YAS1ifeO1O5g00[3S1j!sr,g00[SS1k!s5%AO4Q1fQ!t;-fO2S1lg00\3S1mg00]:S1nfhfffefdfcf_f^fUfTfSfRfQfPfO!y]$LfGfCfBfEg00_0S1o!sw+hf1O3f0OGi213ms'!um$1i222bs!s2$2pB0000g00_MS1pg00`kS1qfcfbfaf`!t?$]f\f[fZfYfXfWfV!tO8KfJfIfHfGfFfEOOfDQ!|e$Q!|`,!|]2!s%/!|`/5O1S1rO1S1sO!|`>O2S1tfCg00bIS1uQ1;O1S1vfBg00bkS1wQ1JO1O7O7S1xg00dSg00f=S1y!x9%g^S1z!sJ$!wF$f!wA%{g00i@ff!y],fg00jaffQ!w{'2O3!sD'g00lJfgQ1Rf0!sF'O4i233buf!v|$3fBO6Q1{Q!x;$n2S1|!x;MfDg00onS1}Q1oQ1f!x;+I!x4%!{%%!t+$|fg!sz&b!wv$!wf7FfBfAfDfCg010NS1~Q1ffgf0O3!t,&!s2$OH!s}'pQ1q!sy&!xwZOOfEQ1tfDQ1vfCQ!wZ+S20g010kQ1Jfff2!vy+BffQ1mQ!vBQQ1}f1!v3,i242!{M&4Q20f1g012^Q!xe$Q!x`&g014BS2!xh&Q1lO2S22O1S23Q1gQ1lQ1hff!~1%2Q1i!s2%!}},!x{,BO4O6S24Q23!u0$Xg015fS25!t%'!~9,hO2S26O2S27Q27!sT$nfjfhfg!ub$af`!vq8IfEfDfGQ!~2-j!wv%!t'/jO2S28f1O3!~L%!y7/S29!v?$4Q21Q27p-!v3%7FS2:Q1Bfi!t&/i!t&5iO2S2;!y2$3fEO3i251ri261qn10112500020010126O2!tH-5Q25Q22Q22!xDX!te/h!te&26!uZ%S2<!{n3O2Q!ym$7b!xX$y!x['Q23!s%$1!wY5gO2S2=O2S2>p-0f0Q!v/%h!tH:!ux%DO3!un5!uf'4!ui1!#7`MQ!uH$G!uH79T!|41O4f0O:!uK&2>!z7%Q!z2+2;O2S2?Q2?!tR&kfi!y}&bfa!}p8JfFfEfH!un/k!xw5kO2S2@!wG'A!y~5B!y~-?!y~$!vp&j!z}728!vp&F!vp7O2!uH-8O2S2CQ2C!y_&lfj!uJ&cfb!#4<7KfGfFfIfH!y_2l!uM5!~\$D!|J+!yk0S2Ef2f1O4!#E3$pB1121f0!w9,27Q29g01;LS2FQ27O!ux&:O2!sH'?Q2BQ2FQ2?O1f1!sC$!s>$CQ2E!s>$CO1f2O4f0!uh-@O2S2GQ2G!x2&mfk!uj&dfc!#7$7LfHfGfJ!uc/m!uc5mO2S2H!#3/:I!t^$GO1f3!tv$g01=0S2J!tg-HO2S2KQ2K!wQ&ofmfl!tk$ffe!#8m7NfJfIfLfK!wQ2o!tl5oO2S2L!wQ9!ti$KO1f5O4ei272H!#3r$7i282H!sK%8!z?$2n210100!y`%!s/$00i292H0!sL$9!s}%Q27!|@+!x?-GQ2Ig01=LS2MQ2Gf1O2!xA$1BfkQ2AfGO3!zZ0DO2S2NQ2N!v/&n!v,&i!~V$!#;t6MfIfHfKfJ!v/2n!v/5nO2S2O!v/;MQ2Nf2O!z_8f!wt%!~{4LO2S2PQ2P!yo&qfofn!x2$hfg!#=y7PfLfKfN!tx/q!tx5qO2S2Q!yo;R!t{$PQ1j!tS%!|c%S2S!v{,o!y272LQ2S!sy$K!w=1!tH-pO2S2TO2S2UQ2U!wL&rfp!uO&ifh!#@J7QfMfLfOfN!wL2r!uR5rO2S2V!#3$:W!uR$U!uR'Tf3f2O4!w\5!s+$0f0Q2D!}H0!z:-PQ!vH4Q1}!vI%X!vIFX!vI12UQ!tl4Q1}!tm9f0!vp,!yL4VO2S2YQ2Y!yL&tfrfq!w%$kfj!#DM7SfOfNfQ!tx/t!vx5tO2S2Z!yL9!u/$Y!u/'V!wm$!#Bb+r!yY%O4S2[!v8,r!x872VQ2[!t0$N!v8$!uP/!tZ-sO2S2\O2S2]Q2]!u_&ufs!ua&lfk!#G07TfPfOfR!tG/u!u_5uO2S2^!u_>]!u_'\!u_2s!yf&4S2_!w|%Q1Bfs!t>/s!u_'\Q2_!t0$OO3!x+-ZO2S2`Q2`!|'&vft!uM&mfl!#IW7UfQfPfSfR!|'2v!uP5vO2S2a!#4Q=`!uP'Z!uP2tf4f3O4!zK$!#;F2^O2S2bQ2b!wN&wfu!u'&nfm!#K\7VfRfQfT!t|/w!t|5wO2S2c!wN>b!t|'^!t|2uf5f4!t|&3!wK%v!v972a!sh'a!sh2vf6f5!sh$3O3fRO3g01?0!uQMfSf6f5f1f0O!#=$-cO2S2dQ2d!xL&yfwfv!sz$pfo!#EU'!sz/X!sr$VfU!xL2y!vN5yO2S2e!xL>d!ud'c!ud2wf7f6!vN&5O4e!sZ$7!s+$!#===!sF$9!t4-4i2:1b!s1$:!s]%i2;1li2<1sn20011!#D`%112;12<!ti%i2=1un0112=01010!sr%=!tF'!s]1=!sW$>1a!sK$>f0O1i2?1e!#Ek$?0102011112>!sG$5O:O9Q1{!wF%fg!w=&i!#O/%d!w,$!#Rz6HfDfCfFfE!w='ffi!#U$&Q1|!#OsLfFQ!#Tl$j!#W4$o!s2+f1OI!#>H6fk!tt&!#DvKfI!tt,m!xR%fm!#6r%!u$+!#@zO!u$$n!sq&n!#5+$S2f!u7+nQ2f!u85!s+$<f0fj!u8&!#IrUffl!tE&l!#<=%!u9%f0i2@2H!#V+$@!z3/!yQ-0!yQB!z0%>O:Q1cffQ1JQ1fg01@afff2O2fBQ1|ff!}:+]f\!#Y%7EfAf@fCfBOFS2gQ20O7S2hei2A1!#Z0$Ai2B2SZ!s2$Bi2C2p!#`O$CQ1]Q1bQ1xQ2h!vX+!v^'Cg01BKfdf=f<O3g01D>fdO1Q10Q1Hf0fC!wz$A!#eX%cO2S2iO6Q1cfg!uA+F0S2jfgf1O2fC!#\ZQOF!#\7%e!#\9^OOfFQ1tfEQ1vfD!#\7-kO7i2D2DA!ud$Df!#4h'Q1Hg01GSS2lf0O1fD!t<$B!u_&dO2S2mO6f4g01I:S2nf1O!|<$XQ!#m2$\!#cF$g01JbS2oO2S2pO3S2qg01LPS2r!t7$@O1S2sQ2s!#[A$LjS2tQ1JfF!t6&\O2S2ug01NKS2vQ1@g01NhS2wf2O1g01PMS2xQ1@!t;$?Q1YO2S2yf0O3S2zO3O4!t_$^Q1A!s%$XQ1OQ1Yf0O2Q1Of0!#e4,9O1O1S2{O1S2|O2O2i2E1c!y8$ES2}!#3/$!#k;$1PmS2~g01QMS30g01QjS31Q31Q2uQ!#jN$2O2S32O2!t/$4O1O2S33O1!s5$6O1S34O2!sQ$@f0O2S35!#B5$1OQ32Q1QQ!#m]%!#fn-!#mZ$3!sd$7O1S38O1S39O2S3!#S3$g01RGS3;Q1KQ31Q33Q35O2fDO2Q1K!vn&fO2S3<Q2u!#oL%Q1N!s3&!s$'i2F5slack!uq$FO2S3=!tk&!xF$]Q2pO3Q2rQ!w~'Q!wy%G!t1&]O2S3>Q!wt$Q2wf3O1Q!wR32}f3!vn'Q2~Q30!u$$1Q3>!v_&3O2S3?!v_1@O1Q!vW$!vM/?Q!uu&Q!up,@!up%E!up/gO2S3AQ3>!up-!s3%!s$'!ug,BQ!#ow-aQ2nf3O1O3f0!u{&_!u{;J!t<&`O2S3C!u{,6!u{96!u{9C!u{&6O2S3D!u{1E!u{7D!u{6E!u{%H!u{/jO2S3FQ3C!u{/C!u{5S3GO2S3H!uX6!sq'aO2S3I!uX,7!uX97!uX9I!uX&7O2S3J!uX1K!uX7J!uX6K!uX%I!uX/kO2S3LQ3I!uX/I!uX7M!xS57!xS&!uf/MQ2i!u\,9!u\99O3S3N!u_62i!u_&!}^$O!u_1P!u_&S3Q!ub0O!ub$S3R!ue1P!ue%K!ue/mO2S3SQ2iO2S3T!uh+!s6%U!uk,S3V!uI,NQ2m!uI,:O1Q!#6B$2yf1O3S3WO3O4S3X!uY0:!x782m!uV&!u#$Y!uV1Z!x7'!#5?$!s:$[!u],Y!xA6ZQ3[O2fL!uZ/nO2S3\Q2m!xA-!s3%!uR']!x95;!x9'!uh$PQ3<!uh,<!uh/3O3S3^!uh%_!uh0=O3S3`!z|7A!uk&=O2S3a!uk1b!xC+c!un&!s3$d!un,a!xM&e!uq1bQ3dO2fO!uq/qO2Q3AO2S3f!{4,!s6$g!ut,h!u+0>O3S3i!u+6!sx%hO2S3j!u6&>O2S3k!u61l!w{15O2S3m!u3,k!w{6lQ3mO2fP!u0/rO2S3nQ3j!w{-!s3%!u'%o!wy5?!#6a&!uA'@O3S3p!wG7L!u7&!v%$q!u71r!wG+s!u:&8O2S3t!u:,q!wG&u!u=1rQ3tO2fS!u=/uO2S3vQ3LO2S3w!u@,!s6$x!uC'y!w5<lO2S3z!t|&BO2S3{!t|1|!w519O2S3}O2S3~!t|'{!w86|Q3}O2fT!ty/vO2S40Q3z!w8/z!tq&41!w65C!w6'!v{2\!t}&DO2S4!#@R043!t}1;O2S44O2S45!t}&!sa%EO2S46!w,%47!u21!v<-oO2S48Q46!t319!t+&<O2S4:O2fW!u^/yO2S4;Q48O2S4<!ua+!s6%=!ud%>!t\0FO2S4!#>f$S4@!t\<pO2S4AQ4!#?\/!tY&=O2S4BO2fX!tY/zO2S4CQ4A!w9-!s3%S4D!w75G!w7'!tg'HO2S4E!tg&F!tg<sO2S4G!sZ&!#:w%!vL,H!tq&@O2S4IO2f[!tq/}O2S4JQ4GO2S4K!tt,!s6$LO2S4Mg01RaS4N!t|-g01SBS4Og01TbS4Pg01UCS4Qg01UbS4Rg01VBS4SQ4RQ!s+&!s%%SO8S4TQ4PQ4Q!s:+!sI6U!sI-S!s%-!sI-V!sl1R!sI4!si1!sF5S4W!sI'!tw6!sI&X!sI-!tW2!sI'Yg01VbS4ZO2S4[O!#?1,O1S4\Q2x!vX,!#yY$!s9AfJ!sF/2vQ1AQ4O!tV$Y!v54!s/0!uj,!uA3!sF6!uA2!vR=R!sf<!sF7Z!uw3]!uD$A!#Kv&=O1S4^!uo,O3S4_O3S4`!s8$!ul%O1S4aO3S4bO3S4cO3S4dO3g01WCS4e!#M{$WnS4fg01XNS4gQ!s%4g01XmS4h!ss%iO1S4j!$4J&S4kO1S4l!#M`,<Q37O1S4mO1S4nO2S4o!{s&DQ1SO1S4pQ4oO2S4qg01YLS4r!#PC&KQ1Af0i2G1xpB012G!s9%Q1Ag01Z1Q1K!#X&$O1i2H1y!sJ$!#Vq$GS4sQ4lQ4pg01ZOS4tg01[4S4u!t&'AQ4fQ4f!t0$!t''!s1,4ug01[SS4!y:%ff0O1!#F?%GS4wQ4kQ4pQ!sD&pO2O<Q4o!s%$!s9%!uF$xO<g01[mS4y!v'$UO2S4z!#Rg$Q1RO2S4{!uH$Y!sB$!s?'VO2!#X[-S4|!sK'!sY$}!#z|$\US4~!s}%f1O3!$:j$i2I2H!#aC$IS50Q!sS$!sd'!s~/!sF$1Q!tg%!w\$52Q!t\+4n!t\+4o!t\253!s|&!tL%4n!tL,!tF'4!tF0!v&$55!tI16!tI&1DQ19O1S57O2S58!tQ,57!v/,!ya$!sH%9!t\3:!t\057!t\5;!t\0!sh0!sF$<!tY&39O2S5=!tQ,39!tQ+3:!tF3>!tF039!tF5?!tF0!sh0!sF$@g01]9S5A!#@H2|O2S5B!#9k%R!#9k15CO1S5D!#BF$5Eg01]ZS5FQ1BQ1AQ34Q1YO3O1S5G!s9'!t''4J!sy&S!sy1O1S5HQ31g01^3S5IQ34g01^PS5JQ5H!t7$O2Q2~!s3'S5KO2O3!v#'Lg01^mS5M!sF%Q4vg01_TS5Ng01`:S5OO2S5P!vg'4O2eS5QO3S5R!#CB%1YQ5K!w1%5K!t>&S5SQ2Jg01``S5T!v@3~!#>\%AfT!uB3!tq&UeS5VQ5UQ1kg01bHS5WO1Q1\Q5WO1g01c4S5XQ1A!s3%RS5Y!s3'd0S5Zg01dTS5[!s;'e?S5\!#h^$g01e^S5]g01f>S5^!#4;$fiS5_!~k'g01gLS5`g01h3S5aQ1AQ!sD%!}x$5bQ12Q4mO1O3S5cO4Q1}O7g01hVQ!tA&Q5]O2S5dg01i8f0f2!vu%ijS5eQ4!sk$fQ1BQ5eg01jJf0f2O2Q4RO3dg01k6!t:$Yf1O3O4S5gi2J4__ffpB212Ji2K8__varmap!s8$Ki2L5__wit!s5$LQ4qf0i2M7__arith!s<$MQ4qe!s0$8!s+$9!s+$Ai2N7__sat12!s7$Ni2O!s7&3!s7$Oi2P!s7&4!s7$Pi2Q!s7&5!s7$Qi2R!s7&6!s7$Ri2S!s7&7!s7$Si2T!s7&!tK%Ti2U!s7&!tV%UO4S5hQ1KQ4fg01kUS5i!wU$\!{G%jQ4oO2eQ1KQ5jQ1`!s2&!y[$!sK$!s:&!#Bj/!#?$'4dQ4!sV$4fQ4hO1!#5&%kQ55Q!#:L2!#:G+4s!sV+1YQ4tQ!#9sKwQ4h!sZ$v!x7%!#9V-xO<S5lQ4zQ4|Q50Q51Q52Q53Q54Q56Q58Q5:Q5;Q5<Q5=Q5>Q5?Q5@Q5EQ5LQ5RQ5SQ!|$'Q!{{/Q!{v&Q!{q&Q5Z!zL,!{b&Q5]Q!{X$!{5'YO2S5mQ5`Q!{-+Q5dQ5g!z$%!yt%!yk&55f0!y`&55eS5n!yc5!yX%!yM%!yB%!y7%!y+%!xy%!xn%!xc'!w[&!x[%!#A-&!x`$o!wk&p!xc%o!xO$S5q!xf-!sV+!sB&reS5s!xq;cQ!sB3fJQ4b!wOgA!wR3g01l5S5tQ1Af1O2S5uQ!#4O+lSS5v!wa9!wx>g01m7S5w!t<$4O2S5xg01mZS5yQ!#4P%bQ12Q38O1!#_K$}O7S5zQ1uQ1f!x}Dx!xr0O8!xt;i2V4__x!#tZ$V!t[$Of0!#NF$5{Q1Kf1!#?Y012Vf0!#8;%VO2f=O!#3n$M!x5+fUO2!~<%!yge!s{,J!~q'S5|!y%24`Q4ag01nAS5}!#DX$n_S5~!zD&4]O2!s1'_O2S60O2S61!~\$K!#Dy%!t%$i2W1n!v#$WS62Q!#4m&Q61O1S63!#4`+63!#4L%!s|&`O2g01o6S64!t?%Q4_O3O6!#5$,`!u5'g01oU!u4-O2S65O6!s$'!#S14JO1O3ei2X3_H4!tl$Xi2Y4LEN!#yc$Y!#yE'11!$%/$!$%80Ai2Z3_H3!s3$Z!sSE[3_!$@]%[!sSE\3_!$@~%\!$&g'!sS<]3_!$A,%]!t$712G!sS-^2_!#JX$^!tT=i2_3DA'!yA$_Q1XQ2qQ3=Q1cQ2;!#yi$Q1g!s2$hfiO1Q1fQ2nf2O1Q1ifiO1O5!$,<-i!$LE'EO4S66!sU$8!$2S%!#~iK!$/'-l!$&q%!$29-!$]{%S67!#zl%g!$/~7!#zpIOOfHQ1tfGQ1vfF!#zl,68O7!#qZ'^!#qZ:IQ1Z!#g3+5!#l@85!#ie71Z!}O&5O2S69!#G:/6:!#nv569!#`L46:!#l7$GO!#ZF,iO2Q1!$gb&Q1N!s3&!s$'!vd$FO2S6;!uH&3G!xa$H!xa-HQ1hfm!xa+6!xa%m!xa3m!xa+IO4S6<!sU$O!xa&p!$Ec%k!wi$!wY7O!wK$M!xa/p!xa?=!xa&!$/^&!xiXOOfLQ1tfKQ1vfJ!xa/>!xa$!xN/!$kZ&bO2S6?!xX,8!xX98!xX86?!xX&8O2S6@!xX1A!xX7@!xX6A!xX%J!xD%3zQ6?!xQ-!s3%!s$'S6BQ!#s|=!#qL%6C!t0$!#sr&3QQ!#pa&!#s55[!#s5%3TO2Q!#rm+S6D!yR$Q!yR-QQ1hfq!yR+:!yR%q!yR3q!yR+MO4S6E!sU$V!$Ek_!yR?!$-{&!$M9&!yZXOOfPQ1tfOQ1vfN!yR/G!yR%!w8$!$qS&eO2S6H!wB,;O1Q!#r~%6I!yO0<!#zy8<!yO&<O2S6!#zy06!#zy+!#rn+6!#zy56K!#rk$N!yB%4AQ3<!yO-!s3%!x;'L!sa$!#tW&3cQ!#qf&!#sh5m!#sh%3fO2Q!#sK&S6M!x~$^!x~-^Q1hfu!x~+>!x~%u!x~3u!x~+QO4S6NQ!$BV%!x~$x!$A=%s!x-$!wv7W!wh$U!x~/x!x~?O!x~&!$J2&!y-XOOfTQ1tfSQ1vfR!x~/P!#95$!xO'?O3S6Q!xR7F!xR&@O2S6R!xR1S!xR+!#sy+6R!xR6S!#sv$RO!#8U,tO2Q3F!xY/F!xW,T!xQ'sQ3}O2S6U!sw$!#tu4}!#tu%3wO2Q!#tU$S6V!xR$e!xR-eQ1hfy!xR+B!xR%y!xR3y!xR+UO4S6WQ!$Ex0zO!$eB&|fzfyfxfw!wf$!wV7[!wH$Y!x^/|!x^?X!x^&!$Gw&!xfXOOfXQ1tfWQ1vfV!x^/Y!x^%!xK2S!xK&!$/K%!#Zt1Q44O2S6Z!xH&42!xH543Q4:O2fV!xH/xO2Q3\!xH/\!xF'[Q1XQ!#u}149Q4B!#uQ%4<O2Q4=O2S6\Q1c!wC/!xu$]!xB,6]Q1hf}!xB+F!xB%}!xB3}!xB+YO4S6^!xB2~!xB'p+01Af~f}f|f{!wM$!w=7_!w/$]!xE-!s^%!xH>_!xH&{!yJ+!xPVOOf\Q1tf[Q1vfZ!xH/`!xH%!#vg&GO!wm%S6aQ!#vd43nQ4E!xY/Q4IO2fZ!wq%5BQ3n!w~/!s3$S6b!wv1!#w,&AO2!#w&%4KO2S6cQ4L!w{1p+01BO2S6d!w~-dQ1h!s?%!x%'J!x%$!s:&!x+0!s:$!x/+]O4S6e!x/1p+01C!x2/E!s8$!s_$!wa$p+01@!wC$!w37!$p;$a!x>2E!x>?f!x>%!s~%!yF'!xIVOOf`Q1tf_Q1vf^!xA/g!xA$!x%3v!xP&K!}c1!wS&!}y$f]!}>-!to$O2Q3v!x4%h!xD&40O2S6ig0206Q1Jfa!}m&wO2S6j!#>M+M!$2Z-EO3O3S6kfAO5S6lQ!#gp'6j!tA%31Q6j!#[a&@Q6kO2!tl$59!tL%mg021]S6nfNO1Q1BQ4u!sQ&2wfN!sQ%iQ1AfNO2O3S6og023NS6p!sO-!th'O!th/GO3S6qO3O2Q4u!tf,4CO2S6r!zr'C!#sZ'!t`&!xB$Wf1Q!#VF%!t#'!tV&@Q6q!u/%sQ64!tF-!t9$6S6t!t9-;!uy+4;Q4fQ6s!uq0uQ!u<0wfP!}0%!t|-!wH%{O2S6v!vn,v!vn$~f0!sa'!uj'IO3S6wO2!w&0!uH&!sS%AfPO2S6xf1O6S6yQ1XQ!v'1Q5~Q6x!t#3HO3!s|2S6zfSp+01Gp+01F!|p+D!|u8!{uXQ2!x[$jS6{Q2xg025WS6|g027?fQO1Q1kQ6|O1O3S6}Q2n!s:$31!#|t&SO1S6~O1S7!#]M&QO2S71O2!$PE%Mf_g028gS72feQ2oQ6{fWQ!#l>+2:WS73Q1JQ2oQ2wQ6{O1O3!#lK&2<AS74!zo3QO1O2S75!w2&!t@$6O3!#ra%4fQ75O1S77!s1$6O1S78O3S79Q4r!#hd&BQ4uO1Q4!tV$1AO1Q4uQ4ug02<h!sn+f1!sI$!zx$!t+$4uf1f0O3g02=E!#|{%!#[A$!#|v%Q75Q77!#i@%77O2Q76Q78!s7'8O2O<f2O4S7:Q79Q74!zC,5BO2S7!#3|&5B!y<&!uY%RO2S7<Q4g!u{%fJO2S7=O1S7>O2S7?O1S7@O2S7A!yO$S7B!#>i$!sv/3!ue$7<O1S7C!s4'!sj$D!#?c,2!z:,7Eg02=hQ7;Q7B!sq0!#l+,31Q7CQ1AQ31!$Q]%!sn$!sD%S7FQ7DO1S7GO2S7HO1S7IO2S7J!t2$g02>Q!t,$;Q4vp-0Q7!~'$B!s1%Q7;O3eO3!#n3@7AQ7Jg02?7S7!$%e%!s%031Q!#n68!u;1!#nf%vQ1Ag02?]!s7%g02@@Q31!xZ&4O2i2`1m!s]$`!~Q%Q5B!wt$!xP$5BO2Q7@Q7I!#ohQ7?Q7HQ7K!zE%!s`/g02@d!se&4fQ31g02ADQ7<Q7C!yn'CO2Q7>Q7G!tD&!se+4g!s]&7Fg02AgQ7=Q7D!s]'DO2O<OBO<OBQ59Q59!u<'9!wL$!s1%Q59O3eO<O6f1O4S7LQ!y-$BKS7M!}I,S!}I%NO1S7O!#7@&fQ7N!s>%PQ!sS'fLO2S7QO1S7R!sN-!~1&S!sN'AfUO2S7TO1S7U!sN-T!sN%V!#nG-g02C0S7W!#{~1p!#@&%!#p?&fX!#6Y%!#~J-7X!#|1$7Y!t3&7!$<#&!#}T$S7Z!s4&!$Aj3p+01E!t-/Z!t-5!#}v%!$&'/7[!#p<<A!t26H!t2/]!t2:S7\Q!$%;4!sj+I!sj/^!u~7]!~9$IQ34Q5JQ7]!$%@,!s3&S7^!$%@,7_Q5M!sA%Q5QO3S7`!#4z+7^O2S7aQ1OQ7^!$$r&7bQ2JQ!$$m3p+01J!tm/_!uY<ceS7dQ7c!#wsa!#wh$!#uj$D!%E<0!%E6-!s%%9!%E&71S7eO2!#xRB!v'&eO2S7f!#x]'7f!#qq_i2a5cstr1!s5$ai2b!s5$!t+%bi2c4cstr!s4$ci2d3AB!sA%di2e4LZS!s4%e!{<'!#q+$BQ5NQ5Og02CaS7gO3Q6p!s9%!s+$Np-0f0g02DGS7hQ2:Q7hn0112E0003!#mE$pB012?Q2JQ7gf0O6Q7hg02DdS7iQ7hf0!#tx%A!#8h&j!#9E%2o!#q|%6{!#9s'dO7g02ECS7kQ6{!#>l-G3S7l!#5o'GOg02Gm!$dX%g02HJf0Q!$dE$!t6$ES7mQ6{!#?7&O2Q5fg02HgS7n!#kx5fQ5B!#Fg+R!#fF8R!#_u-!$3b%!#ew-!#=b%!#Nt/5C!sH$S7ofd!#JC1GO2S7p!sY$!s[/7oQ1G!#Ec'1G!zi'!$e=&6~!zK/qO2S7r!sk8LQ1LQ7p!sf04^O1S7!%MM%S7tO2S7u!t013Q!%WO+S7vO1S7wO2S7x!tb+7xQ7tO2!tC'!t@/!ss6<Q1EO1S7y!u,/zO2S7{!sx,{!vk%!sx%!s$1!x=$FS7|O2S7!$=k$2IBS7~Q2sQ7|fIQ7n!x4&eQ6v!x4,QO1Q6wO3O4S80!x70QO3S81Q!#_]46vQ78!#40-S8!#Z4+!#Mz%fIO2O1S83O2S84!xi,6vO2S85!xl082Q!sN%6fc!xl2FO2S87!s\&8O2S89!sa,86!xr+7r!sJ&:O2S8;!sJ1!xQ$87!wU$S8<Q!wp$8=!vv+8=!wp%!sh%>O2S8?!se08<Q!wR$8@!sZ,@!uf%!sZ%AO2S8BO2S8CO2S8DO2S8EO2S8!u6$GO2S8HfEQ7nQ81Q8GfA!s1$4Q8Ff=!s1$5Q8EQ!#Fs%LQ7EQ7OQ7PQ7RQ7SQ7UQ!#=h0Q7YQ!#;m=7\Q7_Q7`Q7bQ!#8_%!$,'3Q!$+t+Q!$+oU!#8n0!s%D<Q1<Q!{B/!s$7S8IO2Q5`Q5x!$,H&8J!$,HImQ5y!s^,!$,H<!|5$!$,@$KQ8If0O2S8K!zZ%f1!$,@4!zF'LO2S8LfD!$,F+O!#Rx'p+01KO2S8M!$,L7S8!#:V$!$,OLa!s+$b!s+$c!s+$d!s+$e!yA$9Q8D!yA~!#J=1!$3R32I\S8OQ1AQ!s+%!$3^$4O2S8Pf2!#?Q&O4f1!sG05O2S8Qf3!sG,O4!z?Bg02J:S8R!$4LU2J^S8S!ts$!s+-5xQ!$4a%3!#4g'TO3!{2-!s;&UO3!sP'!$wW%2O3S8V!z[$!s>%!uF$W!#@p'!z[@!sX%=!{C2O7S8X!{E+8X!zsCi2f4__x!#88$fi2g4__x!#Sd$gi2h4__x!$0p$hi2i4__x5!s4$i!x=1A!#`H1f0f!#D{/f2O2f3O2Q1Kf4f0!#:Y,!sX+1f!#`q/f3O2S8Yf4!s[%5f1O2!|W1!s+$f!s+$g!s+$h!s+$i!|o/VO2S8Zfs!#97+Y!#97$[!#Fx+a!s8%\Q8LfEO!$Cd$M!#bh28M!sW,`!sW%]!t}/!t/,!#L^%S8^fr!#9m1UO2S8_Q8MO2!~2:`!s/$!~2k;Q8C!~2}p-0Q1!#8PV!#6},!}=9g02KA!s?7f3O6!{|A!}I&!}1%GO2!s1&7qO2O3!|72!|%Ej4__p!#j%$j!ue&8KQ3;f!#>\%!zS:j!#s}$!yS,LQ8\!yD08[O2!tn%8LfDO!$KL$!z3'8^!#?g-!yD>!xl%!yDk?Q8B!#8P~!#8P02xQ5Wg02Keg02LQS8b!#6a$M:S8!sS$4jO2Q!s<$Q!s7&iO2!s1'gQ4h!#6>$O3g02McO2!zG'O3S8d!zL+!#9J-8Pf2Q8QO4f1!#95%3O2O4S8e!#@B`wQ1AQ36O2S8fQ5`g02NOS8g!tA$W!#@a87v!#@,+hO1S8iO2S8j!$FS+8k!#@1+!|T:!#:`TQ!#9b$8f!#9WG8W!#9O3l!}oB!tLH!v7%!v=1!#Gj$mO3S8n!s9'w!#;e$o!t{I!#=#$oQ8m!~F6!~HC!#;C$!#;;$!#;3$!#;'81Kf4Q1Lf3Q8iO2O2S8p!}j'Yf5!#:}&!~s$S8q!#;$2!#;H%!#;$'4O2S8r!#Jg$f5!uz&s!#Jf%t!#J2+t!sA$f2O!#]j1!#;MBfsQ8ZQ8[Q!#:z$kfEO7S8u!uo$!#3r-!#L7$_!tO&v!tO&w!tO,w!#L7$!#48=x!s/$!#48g!#4/~!#4/-!#3'-!~_D!}EF!|&n!{i+z!{i%y!{iOy!sc&3!yu$z!{t~8pQ!{K+!{-%8s!#R0%!#V\+8!#V\$!z|SQ!zf88v!t-&|!t-,|!#S8$!z[>}!s/$!z[fO4!s$/Q1XQ!#X&$!#Wu;!#G&/S8~!%%U0IO2S90O2!si$!#Wb1~Q90O2S91fcO2Q88O!#\N,91!#>y%:!s<28=O2Q8>!#H&'91Q8@O2Q8AO!#Zv1S92eO4Q2JO4g0!s6$3Q1G!#WY$fefcQ87Q8!#{j$;f{!s-&z!s-&y!s-&x!s-&w!s-&vQ1k!&'o$94O3!s$,Q6}O9S95eg02P`fQ!#W8~!#W8W!$\/My!}Z&!#=l+<!s%mT!#Wn>!s$;S96!#Fe'2|O2!#?&'!#WUF5{Q1Of1Q1LQ96!se$S97!#WV38\fI!#WI-8]Q97!|{99!s5%!#8Xf1OQ71Q1Lg02RT!#h,%S99eO2Q4vQ1\Q1d!s%-AQ1AO2!s'2S9:!$&&$9:!}8$9;f\!#9X~!#9X$!z?2!#WV-2O2f!#pG'!#WQC!$cVF!#9%%TQ!#Dl-9<!{8+9<!#8=HS9=!u6'Kf0Q1Lf1!#@s%!$cw$1Lf2!s7&!#7f4S9>f0Q8Zfsfk!#L;'1Kf!#8c$_!s^&!yF8?!s/$!#>x~!#>xh!#RD_J!wJCS9@!x5$KQ!#aw$!#aj1S9Af0fsfj!}<,!sM$r!vs:B!s/$!vs~!vs~!vs@!#7FE!$m?-1T!$m?-9C!{|,C!wXED!tq$Of0Q1VO2!#5~%V!w_3E!{_%i!#5v/_!sO$!wa8F!s/$!#Tbhg02T=S9GQ1Jfeg02U_S9H!$8]$WES9Ig02XfS9J!%^j&2ZGS9KO2!#5j%IO1O3S9LO4S9MQ!sm&Q9KQ2xQ9IQ9Jfb!sP/O4S9Ng02[oS9OQ9MQ9NfXO3g02\JS9P!s8,O4S9QfWfVQ!#ye$!#l==2{!#:m4RO1S9SQ2oO2dQ!#zO-!$vB'6{!$$;,!sw18h!ss1TO2dOl!$H04IO2S9U!$H0+9U!$H0%I!$H0'Q!$H0'I!$H05I!$H0'dO4S9V!sn$!t10JO!$H0,L!s8$!s_$p+01Hp!$>\&!$>M$!$>77!&1&$h!$H61L!$H6=9W!$H6+!$?btOOfgQ1tffQ1vfe!$HK,9XO7ei2k2A!#4#$k!s+%i2l3LZ!{3%l!s9'm2G!$#s$mi2n2DJ!s2$n!%sxAAi2o3LEN!s3$o!$oc1!sS6p3SLK!s3$p!sSEq2HF!s2$q!sREr2BY!s2$r!$r91!sR4!s+$F!sx7!$r20s3Ha!x3%s!tM=O3Q1cfh!zm&2jfhQ2lf1O1O2fD!&BYQOFS9Y!$Se%!$pt]fHOOfGQ1tfFQ1vfE!x}/ZO7!%yF$Di2t5argv!ue%t!$yM$!{2%Q1Hg02\eS9[!%lp/!%lf&2^LS9\!%lf;2`:S9]O2S9^O3S9_Q!%gn29^O3Q!%eB39\!%eB3!sO%!%bk&!%`G39\!%`G-!%^#$3XQ!%[\39\!%[\'3_Q!%Y,$3iQ!%W139\!%W1'3pQ!%U3$3~Q!%SI39\!%SI'45Q!%Q&$4@Q!%O`39\!%O`'4FQ4M!$~G2O!%ME6!%L7/9`!%Hf3R!sI3a!%JY9!sI-b!sI$X!%K0+!s~&V!%Jt9!sa-c!sU$c!tx1!sO7d!%J`9!sI-e!tO-d!%Kw9!sU-f!sI$W!tO'[O2S9g!#S52!s$21S9hQ!%NV`4_Q4aO3S9iO3S9jO3S9kO3S9l!%7',g!s%@kO1S9m!#;40n!s,%oO1S9pO1S9qQ!%KO-<Q16!sH%r!%3?$9s!$Ht@9qQ9r!$G:Q9p!sZ$vQ1AQ9r!%7|1!%7y~!%7yL9r!#{{%!%7vC9s!$>?'9s!%12eO!%7s09h!yd%t!%/n+9t!%=P29hO!%=P@9kQ!%7y;9j!%7y69iQ!%2P4_Q4a!z<1!%R\$9u!y[04!%>Y&9v!ySBu!sV,!%>VP!tI%!sd,!%>`$!$E/'!yg~!ygT8U!y_Jv!y_,v!y_o60O1S9w!yW-w!%D%3_!yW+!%5m+S9x!%5p39\!%5p%!wR$X!s+$!%5aC!s+$Z!sLH[!sLH!%5LC!s+$!%5EC!s+$!%5?=!vf$_Q1XQ9_!%58B9\!%58066Q67Q!%2n19^O3Q!%0OJ9\!%0O06<Q6=Q!%-,+!%'t$6CQ!%&kA9\!%&k06EQ6FQ!%$I%6IQ!$~='!$}[A9\!$}[06NQ6OQ!${9%6QQ!$yT$6UQ!$xwA9\!$xw06WQ6XQ!$vI%6ZQ!$t|'!$tZ$!$tK;9\!$tK06^Q6_Q!$qo%6aQ!$pn$!$pM'!$p;>!{<%!$p;/6eQ6fQ!$mJ%6hQ6iQ6lQ6mQ!$k1%6oQ6tQ6uQ6yQ!$fJ~!$fJ%9]g02anS9yQ6}Q9\!$f+-sO1Q!$eo0Q72feQ9]Q9y!$ej,Q!$ee$9]Q2wQ9y!$ee+!#Za0!$Zn&KO2S9zO1S9!%^N'fQ9z!#dT$|!$Zn+TO2S9}O1S9~!sN-}!sN$:0Q!$\;-U!s;%1O1S:2!sS,:1!s>%3!#7Q0!#[n:!$[V,7p!$62+\!$XL5:4!#u;$:5!t<&:4O2Q7ZQ7a!$ZY/:6!#\m6!$W3q!$V|'!$W31!s/%8O!v5$7!s,%8O!#XC2:9!$W>J:9O2S::!#9D'::!#9Dd!#kJ=!tB$9]O2e!#Z%+9]!#@$&yO!$UR,Q7kQ9y!zO-lQ1AQ7mQ9y!$Tx/Q7nQ7}Q2:Q!$Om080Q!$KUR9{Q9|Q9~Q:0Q:2Q!yzJ:5Q:6Q!$F~~!tjd!$=^~!tjc!$9+~!tjc!$,^x!ta`!$#dz!#}X+Q95eS:;g02ca!#|L1!u0_!#wqm99eS:<O2Q!#w#3!to`!#sBkS:=!tdm!#q3kS:>!tdm!#n6kS:?Q!#lM/9SQ9]!#kr/9]!#RA,y!#=P%!#kQ,!#k?>!#A4%!#k?-9VQ9WQ9XO7!#;1$k!s+-!#g~%pB012!$x/$!#grC!s+$!#gkC!s+$p!sLHq!sLH!#gXi!s+$!#gQP9[!#gQ'9YQ!#et/u4pat!$7E$u!#es4e[S:@!#es8gBS:A!#es<hoS:BO2S:CO3S:D!#es3:C!#es6:A!#es3!sO%!#es;:A!#esH:A!#esH:A!#esH:A!#esH:A!#esE!#dV$!#e9$!#dt4!&3#/!#cE2:E!#cE+!#e?/!sX5!sU$F!s~-!s[$!sg%!s+%!#d]$!sy&!#do&!#d;C!#d?$:GQ!#cB49p!#F[$HO1S:I!#bi2rO1S:JO1S:K!#\?$:L!#\?@:IQ:K!#\:Q:H!sZ$vQ1AQ:K!#bl~!#bl[:K!#blJ:L!#Im+L!#blt:G!x9%M!#\;+:M!#\;2:G!#\;'!#\05:A!#\0~!#\0~!#\0_:D!#\0B:A!#\0E:C!#\0M:A!#\0h:A!#\0h:A!#\0h:A!#\0h:A!#\0k!{<%!#\0~!#\0b:Bg02jbS:NQ6}Q:A!#\0,7!#\0::BQ:N!#\04:BQ2wQ:N!#\09!#E[^!#Y|~D!#Yd&!s%/<Q!#Yb6O!#YbKOO2S:P!#6s+P!#Yb~!#Yb$:B!#Yb/:!&;&%Q:NO!#Yb1:N!#Yb5:N!#Yb0:;g02lTfQQ!#N>+:=Q:>Q!#I=5:B!#I=/:B!#8j,N!#I=P!zA&!#I=~!#I=~!#I=~!#I=Z:@!#I=9!s+$!#I5%Hg02nMS:QfBfYfXf@Q6?O6Q7i!&z],Q2jffQ:QO2fBQ!&z'%f0!%0{%D!sj$304S:R!sj0f2g031[S:S!#FCU!s8%!$'n%!$&Q$T!s2$!$'4,!$+Q2!$+-'!&P#6!sF4[!#Eu@T!$'6S!$/`,!$/:5!#Gv%!&V#-!sI8!u/1S!sF<S!sFK!uo2S:VQ4PQ!s+&UQ4!$/E:!su'Z!v<7W!un/!&UI8S!u:8!uW6!wc0!sF%!xT&!#Kl$!tr5R!t+/!sx&!tF$!#LL/!wN2!tR4T!t+-!#LI$F!ud7!ur4XQ4_O3S:Y!$0_$:ZO3S:[O3S:\O3!#L@+9nO1S:]!#L3'70!#K{%^!#K{A]!sQ$!$/iPn!sZ$!%Nm$0!#K{27WQ1M!&V:,8O1S:_O2S:`O2S:a!#9?%1M!#N+%YQ!s?%b!s4&2~Q1P!s:$!$e#0S:c!#=b/!&OX$!t$%d!&OX+:_O!&OX&!s~%e!sk1f!&O[/:_!&O[3:g!sH&:b!$Ly,IS:h!#NB<AQ6?!t=&iQ!&O0':`!&O0&:j!s9&2iQ!%L@$:`Q5JQ2i!u_&Q2~!s3'S:k!%L@,:lQ5M!sA%Q5PQ:eeS:mO3S:nQ!%LG':k!ui%:k!st&S:o!%LD%2m!sz&peS:qQ:p!#Oxf70!#OxK^!#@'+^!#Oxei2v!&JQ$2!s}%v!#P12T!|C%r!#P1,r!#P13T!$3wA:\Q4eQ!&J9$5lQ:aQ!z92:dQ:fQ:gQ!y&>:iQ:lQ:nQ:oQ!w@%!&GTf!ul+5peQ5qeQ5reS:!$5t::[Q!sB4:WQ:Z!#3>,mO1S:t!#3>'34!#3>%u!#3>At!sQ$!#3>Pm!&V[$Q!$qu%!#3>0!w,k!$5F`z!{?Ju!{?,ue!xFn!{40W!{4%v!{4-v!{44W!{4::YQ4aQ5}Q4u!%f1'Q:XO2Q60O2S:wQ62!xv-oO1S:x!#^C/7O1S:y!x~&z!x~BxQ:y!x~So!sZ$!#^;$y!x~~!x~]!#^A%y!#5GKz!y-,z!y-u:wO1S:{!x~-{!&Ju/:YO2Q!&Jp$!#>w%!&Jp-!sD$!$;o2!#^b4SO!&5Q$!#[=$Z!#jS&33ES:|O2S:}!%o<'2~Q1MQ:`O2!$^D>!s%%9R!#RI2!#RO&~O3Q1cQ2=!#Yi,=Q1hfg!#Nk%SQ1ifgO1!&'L0g!#5>&fCO4Q1fQ26!&0Y%!'tFX!$\g<Q2k!#^G,\Q!ux12u!ux%!u>%WQ!'<t$!#=5+3>!#=5$3>Q!++9$f6!&CQ\!'E--Q:|g0355S;0Q2xQ6|g036dQ:~O!%uw-;1!v_$!we$:JO1O1fFfEfAf2fBQ72fHQ:|Q;0f:!#Y`3|Q2wQ;0!#Y`-W!%z5%^O2S;2!#?B$;3!u_&;2O2Q!#CN-3C!#CN6;4!~4=!#B31H!t0&5Q!#Ax'3<!#Ax/3<!#Ax,!s3&S;6!#Ax,;7Q5M!sA%Q:mO3S;8!wb,;6!wb%;6!#Aq&;9!%g7&A!ss&:eS;;Q;:!#[Ts!$6L1!s+'!$6E$!|54;<!#[^J;<O2S;=!#48';=!#48_!s|&:|!#[@0|!#3\%;0!vV%>!#[C-;0!#[C5;0!$6#31X!#FE,~!#FE%~!wR+?!|t,!z+&!|t$S;@O2Q2:Q7nQ;?Q;@Q;3Q!ymJ;5Q;7Q;8Q;9Q!xEHg038L!$qdU!x^-:~O2S;AO!%4UF;A!$rD0>!%%#+!xf=;?!x[,?!x[`!'x1$JO4Q!%/Y$!%;D$3j!%;D$;BQ7wO2Q7tfHfFQ3jQ1LQ;BQ7zO2!%/L%^!s-&!'$g$;f!''h$;f[!s-&Z!s-&YQ!%/l1;1O9eg0390Q9;f?!xA`9=Q9>f0Q4GfQfI!$}I-P!uE$n!$}I<!vIM!tpa@Q9Af0fQfH!${;1P!te~!teEDQ9E!vW%G!$xA-3n!$xA:!tgN7n!$w+%HQ9HQ9LO4S;C!s9,!$w?,EO!$w?0;DQ9OQ;CQ;Df;O3Q9P!s3,O4f:f9!#gL,|!#gL+;>!#g7&i2w2R!uG%wi2x2HupB012!',j$!#coC!#bx0R!#bx-e!#bu-:fS;E!#caC;E!#ca><MS;F!sjEF!sj9i2y1dn0112y01071112t1112u!s'$01!s$%f:O1i2z2FG!v0$zi2{2B!ws%{Q1cfc!t9,cfbO2f?Q1|fc!#@5'ZfY!#?w6fBf>f=f@f?!'^w'!#@gWfFfEfDfCOOfBQ1tfAQ1vf@!$q9+O7ei2|2Rq!u$$|i2}3FRM!uw$}i2~2M!'lW$~i303SSPpB0130i313QH!s@$31i323GLO!s3$2i332!s2&3i342ST!s2$!%`f$Di353Ha0!s9$5i362SF!s2$6i373FLS!s3$7i383FWE!s3$8i396canary!s6$9i3:2lo!s2$:i3;2st!s2$;!t/$`i3<2fc!s8$<i3=1!t,%=i3>2t6!s2$>i3?2t5!s2$?i3@2t!tj$3@i3A2t3!s2$Ai3B3s11!s3$Bi3C3s1!u'%Ci3D2s9!s2$Di3E2s8!s2$Ei3F2s7!s2$Fi3G2s!t<%Gi3H2s!t<%Hi3I2s!t<%Ii3J2s!t<%Ji3K2s!z2$3Ki3L2a!sn%Li3M2a!sn%Mi3N2a!sn%Ni3O2a!sn%Oi3P2a!sn%Pi3Q2a!sn%Qi3R2!$x{$3Ri3S2!w;&Si3T2s!s>%Ti3U2s!s>%Ui3V2t!sb%Vi3W2t!sJ%Wi3X2t!sJ%Xi3Y2tp!s2$Yi3Z2g!s2%Zi3[2s!s2%[i3\2ra!s2$\pB012yg03>4f0O1ei3]2S!wu%]o").
Qed.
