(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SFModel Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad PrintfModel PrintfFormats Stdio Driver.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Printf_lib F_memset F_memcpy F_fwritex F_pop_arg Printf_mlib F_printf_iface F_printf_core F_printf_snsink F_towrite F_vfprintf F_vsnprintf Printf_pieces Printf_stdio_iface F_vfprintf_stdout.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Printf_bridge.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fprintf () := KReplay.lz_vm "#$dOI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6Driver8diag_msg00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z00C!wIr1PBPrintf_stdio_ifaceCfwritex_stderr_stmt!tG~!tG,F!s2%!tL$_flush!tJz;S!tC,<!u\&wfile!wf25Logic2eq00C!zT@7Z_to_bv!zW>Z02!vc~!vc,9!|X$args!u%A;bv_unsigned!tgs3Lib5Frame3stk!t+xImage5psegsC56Stdlib6ZArith6BinInt1Z2le!sB<3sub!wV~!wV,=FPRINTF_DEPTH!tAu6Layout;GLOBALS_TOP!v/>t!v/=pow!tl|9ssp_cells!x{w3Mem7mem_inv!t-w2FP4frm!~bBD!|_-_in_rang!#3W83and!#:c?Z01!t:A:bv_modulus!#9I;4list!#9G-5Lists7ListDef6Forall!#9Jt!#=m$Prelim7zlength!|x~!|x,7OUT_MAX!uGx5Monad5implM!w9=prod!w9/!sF3unit!#=\v=!v+&pieces5outsk!w:~!w:,:OUT!#>f%!uL}bridge<FLUSH!t;&K!wIA1K!{|A1I!#C`9?!s<2>Riscv!sE+=machine_state!x8w9F_fp!um$Dv!s/&!#Bf&postC!uN;3sn!#=]w6MState2MS!#>c}mkRK!#G@B!#Ats6Common8PropExec7seg_rom!#@=xTree?impl_epost_monoI!t8wNodes4nod!z]v!t/,7at_node!#6j~mbi!{:u!t/%Stdio=!|f'ieces!t7~<!#LF,v!#7=~!#7='A!#3A&diag_postK!#:2@1!#3_<fst!#8%~idge!wP'!s4%!}7}9!}7$!}1$:!t2{3Exc3exc!}4z!t2$5epost!#E274True!#?I~!#<{%!vh$tforall!t;~!t;$Boutsk!#Uh%leavesK!x-~!x-&!#?&2!v~/1!tN~!tN'2!#?C~?vf_to!~},!#5T}>!~;&!tH&!uL~f!#5M'gen_proo!t<~tf@!t</!#]?v!#dO-6s!ws$K!t1~!#eZ+1!#;S~!#<]$_usa!#89t1P:!#3@%lib;A_FMT!t7%!#`g9x!#7Lx3Mem8bytes_a!#I%=app!uw~ib2zb!#LvA2!#[U;6modulo!#[u<opp!sC=add!w89or!#XG-!#W882!|Vy!#W8$3strK4!u-&7Strings6!s-%6s!s,$02!sG45Ascii5ascii!#Pk>bool!sFD2!tNC1C!sG'9micromega;ZifyClasses;rew_iff_rev!x/=of_na!#C~<3nat!#om-!sE7!tWC5mkrelC!xX78!tn%fl!siEappI!tU@0!#<x72eq01!uu<>pow_pos_nonneg!sN<:pow!sJC7div_mod!u_83no!#e'=mul!sC=di!x,==mod!u6$bound!v><:comparison!vE4!sL92!#5Gv9LiaTuning9zify_doneI!xg5:ZM!xr,!uf$!tN$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01K!t8L!sQ77EnvRing5PExpr!stF3Op203!spE7!uM<8B!t_&C!wv@CZ!sT$Checker_s!zT@!#5>$0!sxA=!sx0C!xR<4find!#<3;6!#h/$!yW@2!y9F8!vbE2!wTI5!#5f8eq_ind_r!sD23Nat3add!uv+!#;Z$4List:!uR%_app!#;zB1!#@Uz>!#@U&!#47$!#@>t?F_!#cm&nsink9zb_!#mK%!vf76!vf%!#>aw!#Q+%Formats9!#Dk+!t;w;!t;%Model4parg00K!t6~!t6-!yBt1P;F_vsn!x6%<fmt_!#F{'!zUv!#~:$:ro!t4&b!#?IA7!#Ae%!yf87iff_sym!#<w24Znat5Nat2Z7inj!sf%!t5@9and_morph!sOB!{%$!suD6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!uU+5!uT$8PeanoNa!#4,+!uuB!sIA8inj_succ!sJ>9i!#Bj'!t~59SatDivModCZ_mod!sP&!s,&!#@fG3!#K775False00!xj89!sC$!#3Uv!#U}->!#^c$!#~N$!zk-!#87,7!sI%b!#;+;4andb!#Dw<le!sC?tb!#Gf73and!#]{92ex!#?b7!#<A+3!#<AE6!#<AD!smG!sJ7!#Dw:!#=9D5Psatz!tj8!sO82!tLN!#CXE4!z$u>!#</'!$%<$args_o!#~=u!$#K0Cp!s4/!#Zmx!#:_37IN!$'iw3Lib4Step8rw!$3nx!$4y'7got_ssp!#xKwCells4cell!#?4t!t/31!vA|9ssp_guar!#Sx85proj1!sA=2!#dS~!#dS+!#]=x!#dS$B!|d&cannot_open!#a`~bA!#dY$!t=~!#H/5?!tA~!#4`6I!#4`0!tH-!yG~!yG-3!yG~A!uK&read_error!yF~ib@!yF%!t<}!yE6>!t@~!yD6H!yD1!tG,!yC~!yC-4!t5~!t5-5!zR~>!vY&too_big!zO~ib=!zO%!t9z!zL6;!t=-!#Tf~!#Tf,4!#GSE5!{}~!{}$E!{}1!ux~!zk56!t5~!t5-7!vbu!$6aCstmt".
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
      bytes_at psegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
      va_area m VA slots -> args_ok RSTDERR (q - 352) 80 m lo q (q - VF_FRAME) slots args ->
      printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
      stk psegs m lo q -> (lo <= q - VF_DEPTH) -> (GLOBALS_TOP <= lo) -> (q < 2^63) ->
      ssp_cells m canary -> mem_inv psegs m -> frm0 fc ->
      (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
      (q <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
      Monad.implM psegs (outsk OUT_stderr ps (FLUSH_stderr (St:=St))) ([], st)
        (fun _ bs ms' => vfprintf_stderr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m (snd bs) ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 0x22e8c) fc None m (seg_rom psegs)).

  Theorem vfprintf_stderr_proof : vfprintf_stderr_stmt.
  Proof using FLS FWE.
    unfold vfprintf_stderr_stmt. intros until canary. cbv zeta.
    intros -> -> -> SF BY HF P1 VAA AOK PP FPC ST LO GLO QHI SSP MI FRM HA0 HA QVA VAHI.
    unfold VF_FRAME, VF_DEPTH, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (zb_length fmt) as LZB. rewrite LZB in AB.
    pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z m) as MU1.
    destruct SF as (flags & mode & e & wend & tail & FC & FL40). unfold file_cells in FC.
    (* [comment removed for export] *)
    apply (printf_model_outs psegs OUT_stderr (OUTFP_stderr (St:=St)) fmt args ps r (fun _ => FLUSH_stderr) _ _ _ PP).
    match goal with |- Monad.implM _ _ _ ?Q _ => set (QQ := Q) end.
    ienter.
    carve_frame 368%nat ST.
    (* [comment removed for export] *)
    apply (rw_cells_split_CB psegs _ _ [] 368 junk [] [8; 8; 248; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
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
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m' MUc WMc; clear MUc WMc; try clear MI end.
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
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m4 MUc WMc; clear MUc WMc end.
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
      bytes_at psegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
      args_ok RSTDERR (q - 80 - 352) 80 m lo q (q - 80 - VF_FRAME) [a2; a3; a4; a5; a6; a7] args ->
      printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
      stk psegs m lo q -> (lo <= q - FPRINTF_DEPTH) -> (GLOBALS_TOP <= lo) -> (q < 2^63) ->
      ssp_cells m canary -> mem_inv psegs m -> frm0 fc ->
      (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
      Monad.implM psegs (outsk OUT_stderr ps (FLUSH_stderr (St:=St))) ([], st)
        (fun _ bs ms' => vfprintf_stderr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m (snd bs) ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 0x2279c) fc None m (seg_rom psegs)).

  Theorem fprintf_gen_proof : fprintf_gen_stmt.
  Proof using FLS FWE.
    unfold fprintf_gen_stmt. intros until canary. cbv zeta.
    intros -> -> SF BY HF P1 AOK PP FPC ST LO GLO QHI SSP MI FRM HA0 HA.
    unfold FPRINTF_DEPTH, VF_FRAME, GLOBALS_TOP, STATIC_SPLIT in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (zb_length fmt) as LZB. rewrite LZB in AB. unfold zlength in *.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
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
  apply stderr_wfile0_wfile in SF. repeat (split; [assumption|]). exact Est.
Qed.

Theorem fprintf_diag_proof : forall St : Type, @fprintf_diag_stmt St.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_F_fprintf ()) [] "#+V=p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3p200g0000S10g001WS11g002:S12g002XS13Q!s%1g003=S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%|g003bQ!tt$4NS1<!tk$!tc&=O1Q1;O2Q11Q12Q!td%>!s;$g0053!s>'!u-$?O1S1@O1pB1000fSg005US1A!sS%63g007lg009hf5O1g00;SS1BQ1;fNg00;mS1CQ1:g00<SS1D!vK2Q1<Q!tj&!s5+!s//=O1S1EO1!s$?S1FO2O3g00=1S1GfYf7fNfMf5g00>`S1HQ1:fWO2O6g00?Jg00@hS1If8f6Q!sC%XO2O4g00BHS1Jf7g00BdS1K!sD&YO2S1Lg00CAO2O2Q1Jg00E4S1Mf8O2g00FYS1N!sS&[O2S1Og00G5S1PQ!ug&!w>&Q!s6$<!s%1!sB&R!uC'SO1S1TO2S1U!t+$GRf<f9!s1$I5Q1If=!s2$JUf?!w5$L1S1VQ1:f_!s>$LdS1W!tr%M?S1X!tf&_O2S1YO2Q1NQ1Yg00M]Q!zB%ZO2!s_$NFS1[Q1[Q1A!tW%\g00NfS1]!s;'!s-,Jg00OGS1^Q1Af0!se$PkS1_O2i201ppB0120S1`f0O3S1ag00RXS1bg00T9S1c!so'feO2S1dQ1Ig00TYS1eg00U9S1fQ1dg00V_S1gfeO1Q1ef1g00XOS1hfeO1O5g00Z<S1i!sr,g00Z\S1j!s5%AO4Q1eQ!t;-fO2S1kg00[<S1lg00\CS1mfhfffefdfcf_f^fUfTfSfRfQfPfO!y]$LfGfCfBfEg00^4S1n!sw+hf1O3f0OGi213ms'!um$1i222bs!s2$2pB0000g00^QS1og00_oS1pfcfbfaf`!t?$]f\f[fZfYfXfWfV!tO8KfJfIfHfGfFfEOOfDQ!|b$Q!|],<!|W1<!s87!~+$qO!|Z?2S1rfCg00aMS1sQ1;O1S1tfBg00aoS1uQ1IO1O7O7S1vg00cWg00eAS1w!x1%fbS1x!sJ$!w>$e!w9%yg00hDff!yU,eg00ieffQ!ws'2O3!sD'g00kNfgQ1Qf0!sF'O4i233buf!vt$3fBO6Q1yQ!x3$m6S1z!x3MfDg00nmS1{Q1nQ1e!x3+I!x+%!zy%!t+$zfg!sz&b!wn$!w^7FfBfAfD!vR$oMS1|Q1efgf0O3!t,&!s2$OH!s}'oQ1p!sy&!xoZOOfEQ1rfDQ1tfCQ!wZ+S1}g00ojQ1Ifff2!vy+BffQ1lQ!vBQQ1{f1!v3,i242!{E&4Q1}f1g011XQ!xe$Q!x`&g013<S1~!xh%Q1kO2S20O1S21Q1fQ1kQ1gff!~%%2Q1h!s2%!}u,!x{,BO4O6S22Q21!u0$Wg014`S23!t%'!~1,hO2S24O2S25Q25!sT$mfjfhfg!ub$af`!vq8IfEfDfGQ!~&-j!wv%!t'/jO2S26f1O3!~D%!y7/S27!v?$4Q1~Q25p-0!v3$6@S28Q1Bfi!t&/i!t&5iO2S29!y2$3fEO3i251ri261qn10112500020010126O2!tH-5Q23Q20Q20!xDX!te/h!te&24!uZ%S2:!{n3O2Q1}g016\!xX$w!x['Q2!s%$!x\,!uP,gO2S2;O2S2<p-0f0Q!v/%h!tH:!ux%DO3!un5!uf'2!ui1!#7XMQ!uH$G!uH78!|42O4f0O:!uK&2<!z7%Q!z2+29O2S2=Q2=!tR&kfi!y}&bfa!}p8JfFfEfH!un/k!xw5!|5$>!wG'?!y~5@!y~-=!y~$!vp&j!z}726!vp&F!vp7O2!uH-6O2S2AQ2A!y_&lfj!uJ&cfb!#4<7KfGfFfIfH!y_2l!uM5lO2S2B!|J+!yk0S2Cf2f1O4!#E$$pB1121f0!w9,25Q27g01:<S2DQ25O!ux%28O2!sH'=Q2@Q2DQ2=O1f1!sC$!s>$AQ2C!s>$AO1f2O4f0!uh->O2S2EQ2E!x2&mfk!uj&dfc!#7$7LfHfGfJ!uc/m!uc5mO2S2F!#3/:G!t^$EO1f3!tv$g01;`S2H!tg-FO2S2IQ2I!wQ&ofmfl!tk$ffe!#8m7NfJfIfLfK!wQ2o!tl5oO2S2J!wQ9!ti$IO1f5O4ei272H!#3r$7i282H!sK%8!z?$2n210100!y`%!s/$00i292H0!sL$9!s}%Q25!|@+!x?-EQ2Gg01<<S2KQ2Ef1O2!{;%BfkQ2?fGO3!zZ0BO2S2LQ2L!v/&n!v,&i!~V$!#;t6MfIfHfKfJ!v/2n!v/5nO2S2M!v/;KQ2Lf2O!z_8e!wt%!~{4JO2S2NQ2N!yo&qfofn!x2$hfg!#=y7PfLfKfN!tx/q!tx5qO2S2O!yo;P!t{$NQ1i!tS%!|c%S2Q!v{,o!y272JQ2Q!sy$K!w=1!tH-pO2S2RO2S2SQ2S!wL&rfp!uO&ifh!#@J7QfMfLfOfN!wL2r!uR5rO2S2T!#3$:U!uR$S!uR'Rf3f2O4!w\5!s+$0f0Q2B!}H0!z:-NQ!vH4Q1{!vI%V!vIFV!vI12SQ!tl4Q1{!tm9f0!vp,!yL4TO2S2WQ2W!yL&tfrfq!w%$kfj!#DM7SfOfNfQ!tx/t!vx5tO2S2X!yL9!u/$W!u/'T!wm$!#Bb+r!yY%O4S2Y!v8,r!x872TQ2Y!t0$N!v8$!uP/!tZ-sO2S2ZO2S2[Q2[!u_&ufs!ua&lfk!#G07TfPfOfR!tG/u!u_5uO2S2\!u_>[!u_'Z!u_2s!yf&4S2]!w|%Q1Bfs!t>/s!u_'ZQ2]!t0$OO3!x+-XO2S2^Q2^!|'&vft!uM&mfl!#IW7UfQfPfSfR!|'2v!uP5vO2S2_!#4Q=^!uP'X!uP2tf4f3O4!zK$!#;F2\O2S2`Q2`!wN&wfu!u'&nfm!#K\7VfRfQfT!t|/w!t|5wO2S2a!wN>`!t|'\!t|2uf5f4!t|&3!wK%v!v972_!sh'_!sh2vf6f5!sh$3O3fRO3g01=`!uQMfSf6f5f1f0OJ!vI-aO2S2bQ2b!xL&yfwfv!sz$pfo!#EU'!sz/X!sr$VfU!xL2y!vN5yO2S2c!xL>b!ud'a!ud2wf7f6!vN&5O4e!sZ$7!s+$!#===!sF$9!t4-4i2:1b!s1$:!s]%i2;1li2<1sn20011!#D`%112;12<!ti%i2=1un0112=01010!sr%=!tF'!s]1=!sW$>1a!sK$>f0O1i2?1e!#Ek$?0102011112>!sG$5O:O9Q1y!wF%fg!w=&i!#O/%d!w,$!#Rz6HfDfCfFfE!w='efi!#U$&Q1z!#OsLfFQ!#Tl$j!#W4$n!s2+f1OI!#>H6fk!tt&!#DvKfI!tt,m!xR%fm!#6r%!u$+!#@zO!u$$n!sq&n!#5+$S2d!u7+nQ2d!u85!s+$<f0fj!u8&!#IrUefl!tE&l!#<=%!u9%f0i2@2H!#V+$@!z3/!yQ-0!yQB!z0%>O:Q1bffQ1IQ1eg01?Lfff2O2fBQ1zff!}:+]f\!#Y%7EfAf@fCfBOFS2eQ1}O7S2fei2A1!#Z0$Ai2B2SZ!s2$Bi2C2p!#`G$CQ1\Q1aQ1vQ2f!vX+!v^'Cg01A6fdf=f<O3g01BdfdO1Q10Q1Gf0fC!wz$A!#eP%cO2S2gO6Q1bfg!uA+DQS2hfgf1O2fC!#\ZQOF!#\7%e!#\9^OOfFQ1rfEQ1tfD!#\7,2iO7i2D2DA!ud$Dfd!#4-&Q1Gg01F4S2jf0O1fD!t<$B!u_&dO2S2kO6f4g01G[S2lf1O!|<$WQ!#m#$\!#c>$g01ICS2mO2S2nO3S2og01JlS2p!t7$@O1S2qQ2q!#[A$KFS2rQ1IfF!t6&\O2S2sg01LgS2tQ1@g01MDS2uf2O1g01NdS2vQ1@!t;$?Q1XO2S2wf0O3S2xO3O4!t_$]Q1A!s%$WQ1NQ1Xf0O2Q1Nf0!#e+,9O1O1S2yO1S2zO2O2i2E1c!y8$ES2{!#3/$!#k3$1ODS2|g01OdS2}g01PAS2~Q2~Q2sQ!#jF$2O2S3!t4$D!#ld$2S31O1!s5$6O1S32O2!sQ$@f0O2S3!#B5%1NQ30Q1PQ!#mU%!#p9-!#mR$34O1S35O1S3!sn$7O2S3!#S3$g01P^S39Q1JQ2~Q31Q33O2fDO2Q1J!vn&fO2S3:Q2s!#oD%Q1M!s3&!s$'i2F5slack!uq$FO2S3;!tk&!xF$]Q2nO3Q2pQ!w~'Q!wy%G!t1&]O2S3<Q!wt$Q2uf3O1Q!wR32{f3!vn'Q2|Q2}!v\$~Q3<!v_&3O2S3=!v_1>O1Q!vW$!vM/=Q!uu&Q!up,>!up%E!up/gO2S3?Q3<!up-!s3%!s$'!ug,@Q!#oo-`Q2lf3O1O3f0!u{&_!u{;!t<'`O2S3A!u{,6!u{96!u{9A!u{&6O2S3B!u{1C!u{7B!u{6C!u{%H!u{/jO2S3DQ3A!u{/A!u{5S3EO2S3F!uX6!#v$&aO2S3G!uX,7!uX97!uX9G!uX&!z}$H!uX1I!uX7H!uX6I!uX%I!uX/kO2S3JQ3G!uX/G!uX7K!xS57!xS&!uf/MQ2g!u\,9!u\99O3S3L!u_62g!u_&9O2S3M!u_1N!u_&S3O!ub0M!ub$S3P!ue1N!ue%K!ue/mO2S3QQ2!{D$R!uh+!s6%S!uk,S3T!uI,NQ2k!uI,:O1Q!#6B$2wf1O3S3UO3O4S3V!uY0:!x782k!uV&:O2S3W!uV1X!x7'!#5?$!s:$Y!u],W!xA6XQ3YO2fL!uZ/nO2S3ZQ2k!xA-!s3%!uR'[!x95;!x9'!uh$PQ3:!uh,<!uh/3O3S3\!uh%]!uh0=O3S3^!z|7?!uk&=O2S3_!uk1`!xC+a!un&4O2S3b!un,_!xM&c!uq1`Q3bO2fO!uq/qO2Q3?O2S3d!{4,!s6$e!ut,f!u+0>O3S3g!u+6!sx%hO2S3h!u6&>O2S3i!u61j!w{15O2S3k!u3,i!w{6jQ3kO2fP!u0/rO2S3lQ3h!w{-!s3%!u'%m!wy5?!#6a&!uA'@O3S3n!wG7J!u7&AO2S3o!u71p!wG+q!u:&!w4$r!u:,o!wG&s!u=1pQ3rO2fS!u=/uO2S3tQ3JO2S3u!u@,!s6$v!uC'w!w5<lO2S3x!t|&BO2S3y!t|1z!w519O2S3{O2S3|!t|'y!w86zQ3{O2fT!ty/vO2S3}Q3x!w8/x!tq'~!w65C!w6'!v{2Z!t}&DO2S4!#@R041!t}1;O2S42O2S4!~{%N!sa&EO2S44!w,%45!u20!v</oO2S46Q44!t317!t+&<O2S48O2fW!u^/yO2S49Q46O2S4:!ua+!s6%;!ud$4<!t\0FO2S4!#>f$S4>!t\<pO2S4?Q4!#?\/!tY&=O2S4@O2fX!tY/zO2S4AQ4?!w9-!s3%S4B!w75G!w7'!tg'HO2S4C!tg&D!tg<sO2S4E!sZ&I!t:%!vL,F!tq&@O2S4GO2f[!tq/}O2S4HQ4!wX$I!tt,!s6$JO2S4Kg01Q8S4L!t|-g01QYS4Mg01S9S4Ng01SZS4Og01T9S4Pg01TYS4QQ4PQ!s+&!s%%QO8S4RQ4NQ4O!s:+!sI6S!sI-Q!s%-!sI-T!sl1P!sI4!si1!sF5S4U!sI'!tw6!sI&V!sI-!tW2!sI'Wg01U9S4XO2S4YO!#?1,O1S4ZQ2v!vX,!#yY$!s9AfJ!sF/2tQ1AQ4M!tV$W!v54!s/0!uj,!uA3!sF6!uA2!vR=P!sf<!sF7X!uw3[!uD$A!zQ$E!ug,O3S4\O3S4]!s8$!ud%O1S4^O3S4_O3S4`O3S4aO3g01UZS4b!#Ms$VES4cg01VeS4dQ!s%4g01WDS4e!ss%fO1S4g!$4B&S4hO1S4i!#MX,<Q35O1S4jO1S4kO2S4l!{k&DQ1RO1S4mQ4lO2S4ng01WcS4o!#P;&JQ1Af0i2G1xpB012G!s9%Q1Ag01XHQ1J!#Wz$O1i2H1y!sJ$!#Vi$GS4pQ4iQ4mg01XfS4qg01YKS4r!t&'AQ4cQ4c!t0$!t''!s1,4rg01YjS4s!sP%f0O1!#F7%GS4tQ4hQ4mQ!sD&mO2O<Q4l!s%$!s9%!uF$uO<g01ZDS4v!v'$TO2S4w!#R_$Q1QO2S4x!uH$X!sB$!s?'UO2!#XS-S4y!sK'!sY$z!#zt$ZlS4{!s}%f1O3!$:Z$i2I2H!#a;$IS4|Q!sS$!sd'!s~/!sF$}Q!tg%!w\%~Q!t\+4k!t\+4l!t\250!s|&!tL%4k!tL,!tF&51!tF0!v&$5!tI153!tI&1DQ19O1S54O2S55!tQ,54!v/,!ya$!sH%6!t\37!t\054!t\58!t\0!sh0!sF$9!tY&37O2S5:!tQ,37!tQ+38!tF3;!tF037!tF5<!tF0!sh0!sF$=g01[PS5>!#@@2|O2S5!#F_&R!#9c15@O1S5A!#B>$5Bg01\1S5CQ1BQ1AQ32Q1XO3O1S5D!s9&!t'+4H!sy&S!sy1O1S5EQ2~g01\JS5FQ32g01\gS5GQ5E!t7$O2Q2|!s3'S5HO2O3!v#'Ig01]DS5J!sF%Q4sg01]kS5Kg01^QS5LO2S5M!vg'2O2eS5NO3S5O!#C:%1XQ5H!w1%5H!t>&S5PQ2Hg01_7S5Q!v@3~!#>T%AfT!uB3!tq&ReS5SQ5RQ1jg01`_S5TO1Q1[Q5TO1g01aKS5UQ1A!s3%iS5V!s3'bGS5Wg01bkS5X!s;'cVS5Y!#hV$g01d5S5Zg01dUS5[!#4;$e@S5\!~k'g01ecS5]g01fJS5^Q1AQ!sD%!}x$5_Q12Q4jO1O3S5`O4Q1{O7g01fmQ!tA&Q5ZO2S5ag01gOf0f!vu&hAS5bQ4PO2S5cQ1BQ5bg01haf0f2O2Q4PO3dg01iM!t:$!#z3$4S5di2J4__ffpB212Ji2K8__varmap!s8$Ki2L5__wit!s5$LQ4nf0i2M7__arith!s<$MQ4ne!s0$8!s+$9!s+$Ai2N7__sat12!s7$Ni2O!s7&3!s7$Oi2P!s7&4!s7$Pi2Q!s7&5!s7$Qi2R!s7&6!s7$Ri2S!s7&7!s7$Si2T!s7&!tK%Ti2U!s7&!tV%UO4S5eQ1JQ4cg01ilS5f!wU$Z!{G%gQ4lO2!sG$5gQ1_!s2&!y[$!sK$!s:&!#Bb/!#>x'4aQ4b!t'%Q4eO1!#5&%hQ52Q!#:L2!#:G+4p!sV+1XQ4qQ!#9sKtQ4e!sZ$s!x7%!#9V-uO<S5iQ4wQ4yQ4|Q4}Q4~Q50Q51Q53Q55Q57Q58Q59Q5:Q5;Q5<Q5=Q5BQ5IQ5OQ5PQ!|$'Q!{{/Q!{v&Q!{q&Q5W!zL,!{b&Q5ZQ!{X$!{5'XO2S5jQ5]Q!{-+Q5aQ5d!z$%!yt%!yk&52f0!y`&52eS5k!yc5!yX%!yM%!yB%!y7%!y+%!xy%!xn%!xc'!w[&!x[%!#A-&!x`$l!wk&m!xc%l!xO$S5n!xf-!sV+!sB&oeS5p!xq;`Q!sB3fJQ4_!wOgA!wR3g01jLS5qQ1Af1O2S5rQ!#4O+jjS5s!wa9!wx>g01kNS5t!t<$4O2S5ug01l1S5vQ!#4P%_Q12Q36O1!#_C${O7S5wQ1sQ1e!x}Du!xr0O8!xt;i2V4__x!#tR$V!t[$Nf0!#N>$5xQ1Jf1!#?Y012Vf0!#8;%VO2f=O!#3n$M!x5+fUO2!~<%!yge!s{,J!~q'S5y!y%24]Q4^g01lXS5z!#DX$m6S5{!zD&4[O2!s1'\O2S5|O2S5}!~\$J!#Dy%!t%$i2W1n!v#$WS5~Q!#4m&Q5}O1S60!#4`+60!#4L%!s|&]O2g01mMS61!t?%Q4\O3O6!#5$,]!u5'g01ml!u4-O2S62O6!s$'!#S%4JO1O3ei2X3_H4!tl$Xi2Y4LEN!#y[$Y!#y='11!$%#$!$%00Ai2Z3_H3!s3$Z!sSE[3_!$@U%[!sSE\3_!$@v%\!$&_'!sS<]3_!$@}%]!t$712G!sS-^2_!#JX$^!tT=i2_3DA'!yA$_Q1WQ2oQ3;Q1bQ29!#ya$Q1f!s2$gfiO1Q1eQ2lf2O1Q1hfiO1O5!$,4-i!$L='EO4S63!sU$6!$2K%!#~aK!$-{-l!$&i%!$21-!$]k%S64!#zd%g!$/v7!#zhIOOfHQ1rfGQ1tfF!#zd,65O7!#qR'^!#qR:IQ1Y!#g'+5!#l885!#i]71Y!}O&5O2S66!#G:/67!#nn566!#`D467!#l/$GO!#Z>,iO2Q1YO!#\-+1!#V`/!vd$FO2S68!uH&3E!xa$F!xa-FQ1gfm!xa+6!xa%m!xa3m!xa+IO4S69!sU$M!xa&p!$E[%k!wi$!wY7O!wK$M!xa/p!xa?:!xa&!$/V&!xiXOOfLQ1rfKQ1tfJ!xa/;!xa$!xN/L!vq&bO2S6!#yw,8!xX98!xX86!#yw&8O2S6!#yw06!#yw66!#yw56!#yw%J!xD%3xQ6!#ym-6!#ym/S6?Q!#st=!#qD%6@!t0$!#sj&3OQ!#pY&!#s,5Y!#s,%3RO2Q!#re+S6A!yR$O!yR-OQ1gfq!yR+:!yR%q!yR3q!yR+MO4S6B!sU$T!$Ec_!yR?C!yR&!$M1&!yZXOOfPQ1rfOQ1tfN!yR/D!yR%!w8$O!yL&eO2S6E!wB,;O1Q!#rv%6F!yO0<!#zq8:!yO&<O2S6G!yO1H!yO+!#rf+6G!yO6H!#rc$N!yB%4?Q3:!yO-!s3%!x;'I!sa$!#tO&3aQ!#q^&!#s`5k!#s`%3dO2Q!#sC&S6J!x~$\!x~-\Q1gfu!x~+>!x~%u!x~3u!x~+QO4S6KQ!$BN%!x~$x!$A5%s!x-$!wv7W!wh$U!x~/x!x~?L!x~&!$J&&!y-XOOfTQ1rfSQ1tfR!x~/M!#95$!xO'?O3S6N!xR7D!xR&@O2S6O!xR1P!xR+!#sq+6O!xR6P!#sn$!#}D&!z<$tO2Q3D!xY/D!xW,Q!xQ'qQ3{O2S6R!sw$!#tm4{!#tm%3uO2Q!#tM$S6S!xR$c!xR-cQ1gfy!xR+B!xR%y!xR3y!xR+UO4S6TQ!$Ep0zO2!x^&|fzfyfxfw!wf$!wV7[!wH$Y!x^/|!x^?U!x^&!$Go&!xfXOOfXQ1rfWQ1tfV!x^/V!x^%!xK2Q!xK&CO!#Zt6Q4!vl$W!xH&40!xH541Q48O2fV!xH/xO2Q3Z!xH/Z!xF'XQ1WQ!#uu147Q4@!#uI%4:O2Q4;O2S6YQ1b!wC/}O2S6Z!xB,6ZQ1gf}!xB+F!xB%}!xB3}!xB+YO4S6[!xB2~!xB'p+01Af~f}f|f{!wM$!w=7_!w/$]!xE-!s^%!xH>\!xH&{!yJ+!xPVOOf\Q1rf[Q1tfZ!xH/]!xH%!#v_&GO2!#OD$6^Q!#v\43lQ4C!xY/Q4GO2fZ!wq%5?Q3l!w~/!s3$S6_!wv1!#v}&AO2!#vz%4IO2S6`Q4J!w{1p+01BO2S6a!w~-aQ1g!s?%!x%'J!x%$!s:&!x+0!s:$!x/+]O4S6b!x/1p+01C!x2/E!s8$!s_$!wa$p+01@!wC$!w37!$p3$a!x>2E!x>?c!x>%!s~%!yF'!xIVOOf`Q1rf_Q1tf^!xA/d!xA$!x%3t!xP&K!}c1!wS&!}y$f]!}>-!to$O2Q3t!x4%e!xD'!|X$fg01nMQ1Ifa!}m&wO2S6!#Bi,M!$2R-EO3O3S6hfAO5S6iQ!#gp'6g!tA%2~Q6g!#[a&@Q6hO2!tl$56!tL%jg0204S6kfNO1Q1BQ4r!sQ&2ufN!sQ%fQ1AfNO2O3S6lg021`S6m!sO-!th'O!th/GO3S6nO3O2Q4r!tf,4AO2S6o!zr'!#sZ+!t`&!xB$Wf1Q!#VF%!t#'!tV&@Q6n!u/%pQ61!tF-!t9$6S6q!t9-9!uy+49Q4cQ6p!uq0rQ!u<0ufP!}0%!t|-!wH%{O2S6s!vn,s!vn${f0!sa'!uj'IO3S6!xE$!uH5!sS%AfPO2S6uf1O6S6vQ1WQ!v'1Q5{Q6u!t#3HO3!s|2S6wfSp+01Gp+01F!|p+D!|u8!{uXQ2mg022<S6xQ2vg023iS6yg025QfQO1Q1jQ6yO1O3S6zQ2l!s:$2~!{h$3!#zp$6{O1S6|!|/&QO2S6}O2!$P=%Mf_g0279S6~feQ2mQ6xfWQ!#l>+28dS70Q1IQ2mQ2uQ6xO1O3!#lK&2:IS7!zo4QO1O2S7!zr'QO2S73O3!#ra%4cQ72O1S74!s1$3O1S75O3S76Q4o!#hd&BQ4rO1Q4!tV$1AO1Q4rQ4rg02;0!sn+f1!sI$!zx$!t+$4rf1f0O3g02;M!#|{%!#[A$!#|v%Q72Q74!#i@%74O2Q73Q75!s7'5O2O<f2O4S77Q76Q71!zC,5?O2S78!y<&5?!y<&!uY%RO2S79Q4d!u{%fJO2S7:O1S7;O2S7<O1S7=O2S7>!yO$S7?!#>i$!sv/2~!v-$9O1S7@!s4'!sj$A!#?c,2!z:,7Bg02<0Q78Q7?!sq0!#l+,2~Q7@Q1AQ2~!$QU%!sn$!sD%S7CQ7AO1S7DO2S7EO1S7FO2S7G!t2$g02<Y!t,$8Q4sp-0Q78O2Q1B!s1%Q78O3eO3!#n3@7>Q7Gg02=?S7H!sN'!s%-2~Q!#n68!u;1!#nf%sQ1Ag02=e!s7%g02>HQ2~!xZ&4O2i2`1m!s]$`!~Q%Q5?!wt$!xP$5?O2Q7=Q7F!#ohQ7<Q7EQ7H!zE%!s`/g02>l!se&4cQ2~g02?LQ79Q7@!yn'@O2Q7;Q7D!tD&!se+4d!s]&7Cg02?oQ7:Q7!u]&Q7AO2O<OBO<OBQ56Q56!u<'6!wL$!s1%Q56O3eO<O6f1O4S7IQ!y-$@SS7J!}I,S!}I%KO1S7L!#7@&cQ7K!s>%MQ!sS'fLO2S7NO1S7O!sN-N!sN%P!sN'AfUO2S7QO1S7R!sN-!~Y&S!#nG-g02A8S7T!#{~1p!#@&%!#p?&fX!#6Y%!#~J-7U!#|1$7V!t3&7U!#=[%!#}T$S7!}V'!$Ab3p+01E!t-/Z!t-5!#}v%!$&'/7X!#p<<>!t26H!t2/]!t2:S7YQ!$%;4!sj+I!sj/^!u~7Z!~9$FQ32Q5GQ7Z!$%@,!s3&S7[!$%@,7\Q5J!sA%Q5NO3S7]!#4z+7[O2S7^Q1NQ7[!$$r&7_Q2HQ!$$m3p+01J!tm/_!uY<`eS7aQ7`!#wsa!#wh$!#wy$D!%E83<!s819!%Dz71S7bO2!#xRB!v'&bO2S7c!#x]'7c!#qq_i2a5cstr1!s5$ai2b!s5$!t+%bi2c4cstr!s4$ci2d3AB!sA%di2e4LZS!s4%e!{<'mO2eQ1BQ5KQ5Lg02AiS7dO3Q6m!s9%!s+$Kp-0f0g02BOS7eQ28Q7en0112E0003!#mE$pB012?Q2HQ7df0O6Q7eg02BlS7fQ7ef0!#tx%A!#8h&g!#9E%2m!#q|%6x!#9s'dO7g02CKS7hQ6x!#>l-E6S7i!#5o'ERg02F0!$dP%g02FMf0Q!$d=$!t6$ES7jQ6x!#?7&O2Q5cg02FjS7k!#kx5fQ5?!#Fg+R!#fF8R!#_u-!$3b%!#ew-!#=b%!#Nt/5@!sH$S7lfd!#JC1GO2S7m!sY$!s[/7lQ1F!#Ec'1F!zi'!$e5&6{!zK/nO2S7o!sk8KQ1KQ7m!sf1EO1S7p!sd'qO2S7r!sH1!$fE'=O1S7s!t;/tO1S7uO2S7v!to+7vQ7qO2!tP'!tM/!t$6<Q!sx1wO1S7xO2S7y!sx,y!vx%!sx%!s$1!xJ$FS7zO2S7{Q28g02GES7|Q2qQ7zfIQ7k!xA&eQ6s!xA,QO1Q6tO3O4S7}!xD0QO3S7~Q!#_j46sQ75!#4=-S80!#ZA'!#N/%fIO2O1S8!sD$!xv-6sO2S83!xy080Q!sN%4fc!xy2FO2S85!s\&6O2S87!sa,84!y#+7o!sJ&8O2S89!sJ1!x^$85!wU$S8:Q!wp$8;!vv+8;!wp%!sh%<O2S8=!se08:Q!wR$8>!sZ,>!uf%!sZ%?O2S8@O2S8AO2S8BO2S8CO2S8DO2S8EO2S8FfEQ7kQ7~Q8EfAQ7kQ82Q8Df=!s1$3Q8CQ!#G$%IQ7BQ7LQ7MQ7OQ7PQ7RQ!#=u0Q7VQ!#;z=7YQ7\Q7]Q7_Q!#8l%!$,83Q!$,%+Q!$+|U!#8{0!s%=7wO1!s$7S8GO2Q5]Q5u!$,A&8H!$,AIjQ5v!s^,!$,A<!{y$!$,9$JQ8Gf0O2S8I!zF%f1!$,94!z2'LO2S8JfD!$,?+N!#Rq'p+01KO2S8K!$,E7S8L!s/$!$,HLa!s+$b!s+$c!s+$!u@%e!y,$7Q8B!y,~!#J61!$3K32G_S8MQ1AQ!s+%!$3W$4O2S8Nf2!#?J&O4f1!sG05O2S8Of3!sG,O4!z'Bg02H=S8P!$4EU2HaS8Q!ts$!s+-5uQ!$4Z%3!#4S'RO3!zv-!s;&SO3!sP'!$wH%2O3S8T!z[$!s>%!uF$U!#@i'!z[@!sX%=!{C2O7S8V!{E+8V!zsCi2f4__x!#7|$fi2g4__x!#S]$gi2h4__x!$0i$hi2i4__x5!s4$i!x=1A!#`A1f0f!#Dt/f2O2f3O2Q1Jf4f0!#:E,!sX+1f!#`j/f3O2S8Wf4!s[%5f1O2!|W1!s+$f!s+$g!s+$h!s+$i!|o/VO2S8Xfs!#8{+Y!#8{$Y!#Fq+a!s8%ZQ8JfEO!$C]$M!#ba28K!sW,`!sW%[!t}/!t/,!#LW%S8\fr!#9Y1UO2S8]Q8KO2!~2:^!s/$!~2k9Q8A!~2}p-0Q1!#8<V!#6},!}=9g02ID!s?7f3O6!{|A!}I&!}1%FO2!s1&7nO2O3!|72!|%Ej4__p!#iz$j!ue&8IQ39f!#>H%!zS:j!#sv%!yS+JQ8Z!yD08YO2!tn%8JfDO!$KE$!z3'8\!#?S-!yD>_!s/$!yDk=Q8@!#8P~!#8P02vQ5Tg02Ihg02JTS8`!#6a$K=S8aQ1AQ4gO2Q!s<$Q!s7&fO2!s1'dQ4e!#6>$O3g02KfO2!zG'O3S8b!zL+!#9J-8Nf2Q8OO4f1!#95%3O2O4S8c!#@-`tQ1AQ34O2S8dQ5]g02LRS8e!tA$U!#@M87t!#@/-fO2S8g!$FI+8h!#@-+!|Q:!#:]TQ!#9_$8d!#9TG8U!#9L3i!}lB!tLH!v4%!v:1!#GS$jO3S8k!s9'u!#;b$l!t{I!#<|$lQ8j!~C6!~EC!#;@$!#;8$!#;0$!#;$81Jf4Q1Kf3Q8fO2O2S8m!}g'Wf5!#:z&!~p$S8n!#:}2!#;E%!#:}'!yE$o!#JP$f!#JO&p!#JO%q!#Is+q!sA$f!#]`3!#;JBfsQ8XQ8YQ!#:w$kfEO7S8!#WA$!#3o-!#Kx$]!tO&s!tO&t!tO,t!#Kx$!#45=u!s/$!#45g!#4+~!#4+-!#3$-!~\D!}EF!|&n!{i+x!{i%v!{iOv!sc&3!zC$w!{t~8mQ!{K+!{-%8p!#Qq%x!yS,x!tX$!z|SQ!zf88s!t-&!#WM+8!#WM%!z[>z!s/$!z[fO4!s$/Q1WQ!#Wk$!#W^:6}!~N/S8{!%%C0IO2S8|O2Q1WQ!#WK2{Q8|O2S8}fcO2Q86O!#\D,8}!#>v%8!s<28;O2Q8<!#H#'8}Q8>O2Q8!#Za3S8~eO4Q2HO4g02M5S90Q1F!#WB$fefcQ85Q8>Q2vQ1;f{!s-&z!s-&y!s-&x!s-&w!s-&vQ1j!&']$91O3!s$,Q6zO9S92eg02N^fQ!#Vy~!#VyW!$[}Mv!}Z&!#=i+<!s%mS!#We8!s$AS93!#Fb'2zO2!#?&'!#WRF5xQ1Nf1Q1KQ93!se$S94!#WS38ZfI!#WF-8[Q94!|{99!$jC$!#8Xf1NQ6}Q1Kg02PR!#g{%S96eO2Q4sQ1[Q1c!s%-AQ1AO2!s'2S97!$%x$97!}8$98f\!#9X~!#9X$!z?2!#WS-2O2f!#p='!#WNC!$cLF!#9%%RQ!#Dl-99!{8+99!#8=HS9:!u6'Jf0Q1Kf1!#@s%!$cm$1Kf2!s7&!#7f4S9;f0Q8Xfsfk!#L8'1Jfr!#?@%!s^%!yF8<!s/$!#>x~!#>xh!#RA_H!wJCS9=!x5$IQ!#at$!#ag1S9>f0fsfj!}<,!sM$r!vs:?!s/$!vs~!vs~!vs@!#7FE!$m5-1S!$m5-9@!{|,@!wXE!{s%Nf0Q1UO2!#5~%U!w_3B!{_%i!#5v/]!sO$!wa8C!s/$!#T_hg02R;S9DQ1Ifeg02S]S9E!$8S$U>S9Fg02V_S9G!%^X&2X@S9HO2!#5j%FO1O3S9IO4S9JQ!sm&Q9HQ2vQ9FQ9Gfb!sP/O4S9Kg02YcS9LQ9JQ9KfXO3g02Z>S9M!s8,O4S9NfWfVQ!#y[$!#k~=2y!#:m4OO1S9PQ2mO2dQ!#zE-!$v8'6x!$$1,3!s%F<Q!#vk&!s$9S9QO2dOl!$HN4IO2S9R!$HN+9R!$HN%I!$HN'Q!$HN'I!$HN5I!$HN'dO4S9S!sn$!t10JO!$HN,L!s8$!s_$p+01Hp!$>z&!$>k$!$>U7!&1@$h!$HT1L!$HT=9T!$HT+!$@$tOOfgQ1rffQ1tfe!$Hi,9UO7ei2k2AB!{&$!$|B$ki2l3LZ!{[%l!s9'm2G!$$9$mi2n2DJ!s2$n!%t6AAi2o3LEN!s3$o!$p%1!sS6p3SLK!s3$p!sSEq2HF!s2$q!sREr2BY!s2$r!$rW1!sR4!s+$F!sx7!$rP0s3Ha!x3%s!tM=O3Q1bfh!zm&2hfhQ2jf1O1O2fD!&BoQOFS9V!$T'%!$q:]fHOOfGQ1rfFQ1tfE!x}/WO7!%y\$Di2t5argv!ue%t!$yk$!{2%Q1Gg02ZYS9X!%m-/!%l|&2\@S9Y!%l|;2]nS9ZO2S9[O3S9\Q!%h+29[O3Q!%eX39Y!%eX3!sO%!%c%&!%`]39Y!%`]-!%^=$3VQ!%[r39Y!%[r'3]Q!%YC$3gQ!%WG39Y!%WG'3nQ!%UI$3|Q!%S_39Y!%S_'43Q!%Q@$4>Q!%Ov39Y!%Ov'4DQ4K!$~e2M!%M[6!%LM/9]!%H|3P!sI3^!%Jo9!sI-_!sI$V!%KF+!s~&T!%K29!sa-`!sU$`!tx1!sO7a!%Jv9!sI-b!tO-a!%L59!sU-c!sI$U!tO'YO2S9d!#S]2!s$21S9eQ!%Nl`4\Q4^O3S9fO3S9gO3S9hO3S9i!%7I,d!s%@hO1S9j!#;40k!s,%lO1S9mO1S9nQ!%Km-qO1S9o!%3X$9p!$I5@9nQ9o!$GSQ9m!sZ$sQ1AQ9o!%8=1!%8:~!%8:L9o!#|C%!%87C9p!$>X'9p!%1KeO!%8409e!y_%q!%0/+9q!%=i29eO!%=i@9hQ!%8:;9g!%8:69fQ!%2i4\Q4^!z71!%Ru$9r!yV04!%>r&9s!ySBr!sV,!%>oP!tI%!sd,!%>y$!$EH'!yg~!ygT8S!y_Js!y_,s!y_p|O1S9t!yW-t!%DB3\!yW+!%6-+S9u!%6139Y!%61%!wR$X!s+$!%5zC!s+$Z!sLH[!sLH!%5eC!s+$!%5^C!s+$!%5X=!vf$_Q1WQ9\!%5QB9Y!%5Q063Q64Q!%3/19[O3Q!%0hJ9Y!%0h069Q6:Q!%-F+!%+5$6@Q!%'+A9Y!%'+06BQ6CQ!%$b%6FQ!$~V'!$}tA9Y!$}t06KQ6LQ!${R%6NQ!$ym$6RQ!$y8A9Y!$y806TQ6UQ!$vb%6WQ!$u='!$ts$!$td;9Y!$td06[Q6\Q!$r0%6^Q!$q/$!$pf'!$pT>!{<%!$pT/6bQ6cQ!$mc%6eQ6fQ6iQ6jQ!$kJ%6lQ6qQ6rQ6vQ!$fc~!$fc%9Zg02_]S9vQ6zQ9Y!$fE1<Q15O1S9wO1O1Q!$f=0Q6~feQ9ZQ9v!$f8,Q!$f3$9ZQ2uQ9v!$f3+!#[9M!#[3;!$Zi,7!#Tf+f\!$W_59!#r~$S9!%a,&9xO2Q7WQ7^!$Yl/9z!#\26!$VFq!&~1-<!s548!#;2${!s,%|O!#VC3}!$VQJ9}O2S9~!#8>+~!#8>d!#jg=!tB%ZO2e!#YF+9!%vt%Q9vO!$Te,Q7hQ9v!y<-iQ1AQ7jQ9v!$T3/Q7kQ7{Q28Q!$Ns07}Q!$J[p!yz;9yQ9zQ!$F@~!$F@D!tjB!$<x~!$<xC!tjB!$8F~!$8FC!tjB!$+{~!$+{:!taB!$#%z!#|u+Q92eS:0g02aP!#{iO!u0A!#w6m96eS:1O2Q!#vDQ!toB!#r_kS:2!tdm!#pPkS:3!tdm!#mSkS:4Q!#kj/9PQ9Z!#k7/9Z!#Q;,v!#=P%!#jF,!#j4>!#@-%!#j4-9SQ9TQ9UO7!#;1$k!s+-!#fs%pB012!$wB$!#fgC!s+$!#f`C!s+$p!sLHq!sLH!#fMi!s+$!#fFP9X!#fF'9VQ!#di/u4pat!$6b$u!#dh4cJS:5!#dh8e1S:6!#dh<f^S:7O2S:8O3S:9!#dh3:8!#dh6:6!#dh3!sO%!#dh;:6!#dhH:6!#dhH:6!#dhH:6!#dhH:6!#dhE!#cK$!#d-$!#ci4!&22/!#b:2::!#b:+!#d4/!sX5!sU$;!s~-!s[$!sg%!s+%!#cR$!sy&!#cd&!#c0C!#c4$:<Q!#b749mO1O1S:=O1S:>!#[-/<Q9wO1S:?O1S:@!#[9$:A!#[9@:>Q:@!#[4Q:=!sZ$sQ1AQ:@!#af~!#af[:@!#afJ:A!#Im':A!#aft:<!x9%B!#[5+:B!#[52:<!#[5'!#[&5:6!#[&~!#[&~!#[&_:9!#[&B:6!#[&E:8!#[&M:6!#[&h:6!#[&h:6!#[&h:6!#[&h:6!#[&k!{<%!#[&~!#[&b:7g02hLS:CQ6zQ:6!#[&,7p!#Zu9:7Q:C!#Zu4:7Q2uQ:C!#Zuo!#E[$!#Y|~D!#Yd&!$130!#Yb5:D!#YbJ:DO2S:E!#6s+E!#Yb~!#Yb$:7!#Yb/:7!#6v&!%[1$!#Yb,:C!#Yb5:C!#Yb0:0g02j>fQQ!#N>+:2Q:3Q!#I=5:7!#I=/:7!#8j,C!#I=P!zA&!#I=~!#I=~!#I=~!#I=Z:5!#I=9!s+$!#I5%Gg02l7S:FfBfYfXf@Q6<O6Q7f!&yh,Q2hffQ:FO2fBQ!&y6%f0!%0%%D!sj%m^S:G!sj0f2g02oES:H!#FCU!s8%!$&c%!$%F$R!s2$!$&%,!$'F2!$&{'!&O26!sF4Y!#Eu@I!$&'S!$-U,!$-/5!#Gv%J!tg-!sI8!u/1Q!sF<Q!sFK!uo2S:KQ4NQ!s+&JQ4!$-::!su'X!v<7L!un/!&TT8Q!u:8!uW6!wc0!sF%!xT&!#Kl$S!tr4P!t+/!sx&!tF$!#LL/!wN2!tR4R!t+-!#LI$;!ud7!ur4MQ4\O3S:N!$/T$:OO3S:PO3S:QO3!#L@+9kO1S:R!#L3'6|!#K{%S!#K{AR!sQ$!$-cPk!sZ$sQ1AQ6|!#K{27TQ1L!&UM,8O1S:TO2S:UO2S:!%KT&1!&mo&XQ!s?%!%KT,1O!s:$!$dD0S:X!#M#0vQ1QQ!t$%Y!&Nk+:!&SG+!s~%Z!sk1[!&Nn/:T!&Nn3:\!sH&:W!$L>,IS:]!#NB<>Q6<!t=&^Q!&NC':U!&NC&:_!%L-&gQ!%KS$:UQ5GQ2g!u_&Q2|!s3'S:`!%KS,:aQ5J!sA%Q5MQ:ZeS:bO3S:cQ!%KZ':`!ui%:`!st&S:d!%KW&k!sz&eeS:fQ:e!#Oxf6|!#OxKS!#@'+S!#Oxei2v!&Id$2!s}%v!#P12!%@<$:!&I\,:!&I\3:I!$2qA:QQ4bQ!&IL$5iQ:VQ!z92:YQ:[Q:\Q!y&>:^Q:aQ:cQ:dQ!w@%!&Fgf!ul+5meQ5neQ5oeS:h!u?;PQ!sB4:LQ:O!#3>,jO1S:i!#3>'3!&Ay$S:j!#3>Ai!sQ$!#3>Pj!&Un$Q!$q:%!#3>0!w,k!$4@`w!{?Jj!{?,je!xFn!{40L!{4%k!{4-k!{44L!{4::NQ4^Q5zQ4r!%eD'Q:MO2Q5|O2S:lQ5~!xv-lO1S:m!#^C/7O1S:!$A6$S:o!x~BmQ:n!x~Sl!sZ$!#^;$n!x~~!x~]!#^A%n!#5GKo!y-,o!y-u:!wl$p!x~-p!&J0/:NO2Q!&J'$!#>w%!&J'-!sD$!$:i2!#^b4HO3e!#j'+Z!#jS&30oS:qO2S:r!%nO'2|Q1LQ:UO!$\_E9O!#RI2!#RO&sO3Q1bQ2;!#Yi,;Q1gfg!#Nk%HQ1hfgO1!&&_0g!#5>&fCO4Q1eQ24!&/l%!'sQX!$[\<Q2i!#^G,\Q!ux12s!ux%!u>%VQ!'<#$!#=5+3<!#=5$3<Q!+'<$f6!&Bd\!'D9-Q:qg032ZS:tQ2vQ6yg034IQ:sO!%u2-:u!v_$!we$:?O1O1fFfEfAf2fBQ6~fHQ:qQ:tf:!#Y`3qQ2uQ:t!#Y`-T!%yH%^O2S:v!#?B%w!u_&:vO2Q!#CN-3A!#CN7x!~4<!#B32E!t0&yQ!#Ax'3:!#Ax/3:!#Ax,!s3&S:z!#Ax-{Q5J!sA%Q!#Aq$|!#Aq,z!#Aq%z!#Aq'}!#Aq%3?!ss&~eS;0Q:~!#[Ts!$6L1!s+'9{!|58;1!#[^J;1O2S;!&_L+;!&X``!vI'q!#[@0q!#3\&!&+5$;3!#[C/t!#[C6t!$6#31W!wR-s!wR&s!wR';4!|t,!z+&!|t$S;5O2Q28Q7kQ;4Q;5Q:wQ!ymJ:yQ:{Q:|Q:}Q!xEHg0361!$q%U!x^-:sO2S;6O!%3rF;6!$qa0>!%$D+!xf=;4!x[,4!x[`!'w<$HO4Q!%-v$!%:a$3h!%:a$;7Q7uO2Q7qfHfFQ3hQ1KQ;7Q7xO2!%-i%^!s-&]!s-&\!s-&!'$&$;f!'''$;fYQ!%/11:uO9eg036UQ98f?!xA`9:Q9;f0Q4EfQfI!$|f-P!uE$l!$|f<!vIM!tpa=Q9>f0fQfH!$zX1P!te~!teEAQ9B!vW%G!$w^-3l!$w^:!tgN7k!$vI%HQ9EQ9IO4S;8!s9,!$v\,!'-;%!$v\';9Q9LQ;8Q;9f;O3Q9M!s3,O4f:f9!#gL,q!#gL+;3!#g7&i2w2R!uG%wi2x2HupB012!'+}$!#coC!#bx0G!#bx-e!#bu,38KS;:!#caC;:!#ca=3:2S;;!sjE;!sj9i2y1dn0112y01071112t1112u!s'$01!s$%f:O1i2z2FG!v0$zi2{2B!ws%{Q1bfc!t9,cfbO2f?Q1zfc!#@5'ZfY!#?w6fBf>f=f@f?!'^&'!#@gWfFfEfDfCOOfBQ1rfAQ1tf@!$p-+O7ei2|2Rq!u$$|i2}3FRM!uw$}i2~2M!'kb$~i303SSPpB0130i313QH!s@$31i323GLO!s3$2i332!s2&3i342ST!s2$!%`$$Di353Ha0!s9$5i362SF!s2$6i373FLS!s3$7i383FWE!s3$8i396canary!s6$9i3:2lo!s2$:i3;2st!s2$;!t/$`i3<2fc!s8$<i3=1!t,%=i3>2t6!s2$>i3?2t5!s2$?i3@2t!tj$3@i3A2t3!s2$Ai3B3s11!s3$Bi3C3s1!u'%Ci3D2s9!s2$Di3E2s8!s2$Ei3F2s7!s2$Fi3G2s!t<%Gi3H2s!t<%Hi3I2s!t<%Ii3J2s!t<%Ji3K2s!z2$3Ki3L2a!sn%Li3M2a!sn%Mi3N2a!sn%Ni3O2a!sn%Oi3P2a!sn%Pi3Q2a!sn%Qi3R2!$wp$3Ri3S2!w;&Si3T2s!s>%Ti3U2s!s>%Ui3V2t!sb%Vi3W2t!sJ%Wi3X2t!sJ%Xi3Y2tp!s2$Yi3Z2g!s2%Zi3[2s!s2%[i3\2ra!s2$\pB012yg03;Yf0O1ei3]2S!wu%]o").
Qed.
