(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX Bytes InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree Keeps FmtFp F_fmt_fp_lib Printf_fmts Printf_pieces.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim STree Monad Stdio Driver Adapter Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import CTree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import CMonad CMonadX ProgAC.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require AdapterC DriverC HarnessC.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg ABase RtCells AProto AMalloc_iface AUri_kit AHarness_iface F_syscalls StdioFiles Stdio_kit Stdio_kit2 Stdio_iface F_printf_iface MonadF Strnlen_iface I_printf_formats I_read I_memcpy ADriver_iface AD_kit AD_ctx AD_diag AD_main_A AD_main_B1 AD_main_B2 AD_main_B3 AD_main_B4 AD_main_C.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import CProto CProtoX.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AD_main_D () := KReplay.lz_vm "#$nuI47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4Spec<AsanProgDeps3APS00C!t7tLibA5ExecF9footprintC!uEx8AsanCtrl4aptrI45stdpp9bitvector;definitions2bv00K!w:=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!yC,4Init9Datatypes6option00!sH25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!v0>Z01!w}y6Driver9COUNT_MAXC:!t5sUnpW5AsanW=AM!sE%iface5AHEAPC!|k~!|k&5aps_mK!w};4list02I!uo~5ABase6ablock00K!t9~!t911!t9~!t9,kind01!w#B1!yp~W9AF_atexit:atx_cellsRC<!t?~AD_main_D7CANSEC11D6ABASE2!u^~W:StdioFiles;stdout_file!|S~!|S'6aps_so!x3~!vr,A4RNGS!t9~W8AUri_kit!uM$ok!v_t3Lib8RunConst4ATOP!uE~W6AD_ctx3ALO!#9r72eq!#9q=3add!#9r?2!#@#x6Shadow5KHIGH!tl=pow!sC<6modulo!yA~!yA-implMA!|zy5Monad5mbind!#?G;4unit!#DUv!~L47afree_M!uc~d4mret!#3V~!#3V'C6RQEXIT!~Dx6MState2MS!t,x5Frame3mkRC!#Gz?7Z_to_bv!~#@3C!#>M~ABase3ATPK!#GHB!#3Wt6Common8PropExec7seg_rom!ug~W4AImg5asegs!xi~3st!#:=x3Mem7mem_inv!#:;~!#:;%7AMFRAME!t9~!t9'5ASTAT!t7~W;Stdio!#L6$=stderr_wfile0!wqx4Step8rw!#FW$!#E7~:F_syscalls9ssp_guardI!{DxCells4cell00K!t0~!t0$1!#YR~3rng!#@N<sub!#6u~!#6u$6al_top!#<=~9!{Z%kit4rrng!#V#~=A!#W=$!|o%4RFMT!uP~!uP-8RB!#Mm$!#4T~6MonadF4rng!#CRy6Prelim7zlengthC!#<~'5Lists7ListDef3map!#?<@;bv_unsigned!sl<nthI!#UR@0!#>P;3nat01!#IV<of_natC!#?7;!uW%!t,A2!#J=~!#J='@!#J=$_from_evtF!#3xyStepF<sf!t2$_stepI!#ch9?!s<2>Riscv!sE+=machine_state00K!#f2C1!yCAD!#EY%_obligation_1K!#eU?5Instr5instr08!sRHaluop0!s~B!#fU&4tree02!sSO1!#F<C!sH3!#Sj+1C!wQY:fetch_wor!#Oc=bool!|X>!sF%2!tPZ8is_ecall!tN=prod00I!x>M!tz>!sr$1!#kaADecodeC:d!s-$_any!#ZEx!|`$ast8sf_congTK!vbY>!|_'result!uVC3Sem5alu64!#naH4sex!#5`2!z9%8eq_trans!#Mm~pExec8alu_addi!#Fe|D!#9f&_!#3U&add!um87f_equal!#94;7add_0_r!}f84True01!vo<ind_r!#5G@6!tk&!#VU};lit_add_lit!#6IM3!|8~ast:sf!z/%MR!}I~!}I-1!t5~ast7sf_btgt!#JC~9evtF_done!#?u~!#?u';!#?u%bind!$$Ox5Stdio9!#nE%st00!uO~!uO,8aps_rest!#KG~!#KG0:dfree_po!tC~!tC47!tC%M!#?S8or01C4!#5N%!#H^$4List2In!#4=~<!#7C'lit!#9dz7RunDraw:atop_range!#81;>pow_pos_nonne!#T4<2ltI!#8T<!#p&<:pow!t&'!w5'9micromega9SatDivModCZ_mod!sP&!s,&I!sW5:ZM!s1';!t8%!vV$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@!sbA2I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!t<<4!$${&!t\D5!sJF4K!u$L!tA77EnvRing5PExpr!sI8!st13Op2!wk8!sp22!#I1<unit!uvH!t5F!sIF7!uJI5!x><8B!t_&!sH6!{K-CZ!sT$Checker_sound!#N&A1!sxA=!sx0!sR6!{C&4find!#aX~!#aX$;AFREE_STACK!vrI!z0F4!#Ge73not!uG~!uG&8!uG%PC!zJF7!#8K75Fals!#8L>7div_mod!#f[<mu!#KE<3div!sC<=mod_pos_bound!sMAneg!sM25!u\$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!#>ev9LiaTuning9zify_doneK!|4@!#9S/3!zWD!#:P%4!zY>3Pol!zzG5!#Id~7rng_sub!t2y6ITreeA5fp_le!$1h9x00!#D8~6ret_pc!#G6~!$Cu0:aheap_pres!tC~!tC23aci!#4x~!#4x$9lb_remov!#P%y3U1A=AHarnessIface@astk_shadow!vq%!y[76!#XU$!sB<sym!#XJ~;!yy%_even!xa~!xa29AI_hb_ids!#D|'!#Mv,5NoDup!#RI~!#wx'!tS%!#SZ~!#SZ'?!z?+_headA!#vk~!$H9+@!$H9+!s_%!#vs~6AD_kit4dcli!t6~!t6'?m!sR$_of_d!#V6~!vp18atx_addrI!#V3:0!ur~!ur$ctx6ci_drv!#f28and_i!#H%3!to,2!#YX~!#YX0>drv_img!#Va$s!$OU~!$OU6A!$OU$_after_adrv!tP~!tP8:!zY$!tI%:!tI~!tI'A9RNGS_mon!$H@~!$H@+:!#d2%!$DV~!{],<a!u[$return!~N~!~N-Batx_exit_of!$W[&!#52~!#52$B!$V8,_m!#7`~!x=1>!$VA$_of!#f~~!tB$!$=6-B!$=6/!$X~y!#JX+8!#JX%'!t3~F4evtF".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Ltac fix_ret := match goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
  lazymatch n with Zpos _ => idtac end; replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; rpc) end.
Notation wz := (Z_to_bv 64).
Notation gpv := (Z_to_bv 64 0x10800).
Notation tpv := (Z_to_bv 64 ATP).

Section CANSEC1. Context {rc : runConstT}.
(* [comment removed for export] *)
Local Lemma implMAC_liftA : forall {X} RNG (m : @Monad.M APS X) s Q ms, implMA RNG m s Q ms -> implMAC RNG (clift m) s Q ms.
Proof. intros X RNG m s Q ms H. apply implMAC_lift. exact H. Qed.
Local Lemma implMAC_lift_bindA : forall {X Y} RNG (m : @Monad.M APS X) (f : X -> MC APS Y) s (Q1 : X -> APS -> footprint -> machine_state -> Prop) Q ms,
  implMA RNG m s Q1 ms -> (forall a s' RNG' ms', Q1 a s' RNG' ms' -> implMAC RNG' (f a) s' Q ms') -> implMAC RNG (cmbind (clift m) f) s Q ms.
Proof. intros X Y RNG m f s Q1 Q ms H K. eapply implMAC_lift_bind; [exact H| exact K]. Qed.
Lemma implMA_retb : forall {X Y} RNG (a : X) (f : X -> @Monad.M APS Y) (s : APS) Q ms,
  implMA RNG (f a) s Q ms -> implMA RNG (Monad.mbind (Monad.mret a) f) s Q ms.
Proof. intros X Y RNG a f s Q ms H. exact H. Qed.

(* [comment removed for export] *)
Section D.
  (* [comment removed for export] *)
  Variable AI : AMallocIface.
  Notation CI := (aci AI).
  Variable rng_fs : alayout -> footprint -> Prop.
  Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
  Variables (usp TID : Z) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word) (RSTK : region) (canary : word) (L : alayout).
  Hypothesis RSTK_lo : r_lo RSTK <= ALO usp.
  Hypothesis RSTK_hi : usp + -128 <= r_hi RSTK.
  Hypothesis RSTK_rlo : ATOP <= r_rlo RSTK.
  Hypothesis USP16 : usp mod 16 = 0.
  Hypothesis USPLO : ATOP + 8388608 <= usp.
  Hypothesis USPHI : usp + 24 <= 2^47.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv CI.
  Hypothesis CI_WF : forall iv, In iv CI -> 0 <= fst iv.
  Hypothesis HT : 0 < TID < 4194304.
  Hypothesis SPG : usp = al_sp0 L.
  Hypothesis BOT : ATOP + 4096 <= ALO usp.
  Hypothesis DMALLOC : dmalloc_stmt AI.
  Hypothesis DFREE : dfree_stmt AI.
  Hypothesis DFREEN : dfree_null_stmt AI.
  Hypothesis ASHENV : ashenv_law AI.
  Hypothesis FUZZ : fuzz_oneA_stmt AI rng_fs.
  Hypothesis HSTRN : strnlen_a_stmt.
  Variables (argv : list (list byte)) (P0 P1 : Z) (slack0 slack1 : list byte) (RA0 RA1 : region).
  Hypothesis VARGV : valid_argv argv.
  Notation argc := (Z.of_nat (length argv)).
  Notation arg0 := (map bv_unsigned (nth 0 argv [])).
  Notation arg1 := (map bv_unsigned (nth 1 argv [])).
  (* [comment removed for export] *)
  Variable J8 : list byte.
  Notation ABASE' := (ABASE usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK canary).
  Notation AMFRAME' := (AMFRAME usp S0 S1 S2 S3 S4 S5 S6 S7 J8).
  Notation LO := (ALO usp).
  Notation RNGS' := (RNGS rng_fs usp RSTK L argv P0 P1 slack0 slack1 RA0 RA1).
  Notation AARGV' := (AARGV usp argv P0 P1 slack0 slack1 RA0 RA1).
  Let WOKo := WOK_outside usp USP16 USPLO USPHI.
  Let geoA' := geoA usp USP16 USPLO USPHI.
  (* [comment removed for export] *)
  Hypothesis UM_e48 : In [AMALLOC_PC; 0x8c4d4] (al_U L).
  Hypothesis UM_e9c : In [AMALLOC_PC; 0x8c528] (al_U L).
  Hypothesis UF_ec0 : In [AFREE_PC; 0x8c54c] (al_U L).
  Hypothesis UF_ff0 : In [AFREE_PC; 0x8c67c] (al_U L).
  Hypothesis UM_14c : In [AMALLOC_PC; 0x8c7b4] (al_U L).
  Hypothesis UF_1a0 : In [AFREE_PC; 0x8c848] (al_U L).
  Hypothesis UM0 : In [AMALLOC_PC] (al_U L).
  Hypothesis UF0 : In [AFREE_PC] (al_U L).
  (* [comment removed for export] *)
  Notation GST pc x1 t0 t1 t2 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 (Z_to_bv 64 (usp + -128)) gpv tpv t0 t1 t2 (Z_to_bv 64 2) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom asegs)).
  (* [comment removed for export] *)

  Notation ioS := (ioA AAllocAsan).
  Notation BUF' := (BUF AI L).
  Notation RUN0' := (RUN0 AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L argv P0 P1 slack0 slack1 RA0 RA1 J8).
  (* [comment removed for export] *)
  Hypothesis HUL : HU L.
  Hypothesis TRUN : atarget_run_stmtA AI rng_fs.

  (* [comment removed for export] *)
  Notation GST8 pc x1 t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 (Z_to_bv 64 (usp + -128)) gpv tpv t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom asegs)).

  (* [comment removed for export] *)
  Definition ABASE2 (mm : amem) : Prop :=
    stk asegs mm LO (usp + -128) /\ mem_inv asegs mm /\ AMFRAME' mm /\ ASTAT TID mm /\ stderr_wfile0 mm
    /\ rw_cells asegs mm ssp_guard [C8 canary].

  (* [comment removed for export] *)
  Lemma dpost_adrv : forall LB SP m m', aheap_pres CI LB SP m m' -> astk_shadow_pres SP m m' -> adrv_pres AI LB SP m m'.
  Proof.
    intros LB SP m m' HP HS a Ha Hc _. exact (magree_of_dpost _ _ _ _ _ HP HS a Ha Hc).
  Qed.

  Lemma adrv_magree : forall LB SP m m', adrv_pres AI LB SP m m' ->
    magree asegs (fun a => dcli CI LB SP a /\ ~ rin_ivs atrun_ivs a) m m'.
  Proof. intros LB SP m m' H a Ha [Hc Hn]. exact (H a Ha Hc Hn). Qed.

  Local Ltac not_ivs := unfold atrun_ivs, rin_ivs, AINIT_FLAG, AATX, AATX_N; cbn [fst snd]; lia.   (* [comment removed for export] *)

  Lemma ABASE2_after_adrv : forall LB m m',
    adrv_pres AI LB (usp + -128) m m' -> stk asegs m' LO (usp + -128) -> mem_inv asegs m' ->
    AMFRAME' m -> ASTAT TID m -> stderr_wfile0 m -> rw_cells asegs m ssp_guard [C8 canary] ->
    ABASE2 m'.
  Proof.
    intros LB m m' HPR ST' MI' FR AS SE GU.
    pose proof (adrv_magree _ _ _ _ HPR) as AG.
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). pose proof RSTK_rlo as RSC. atop_facts. unfold KHIGH in G3.
    split; [exact ST'|]. split; [exact MI'|].
    split. { unfold AMFRAME in *. eapply rw_cells_magree; [exact AG| exact FR|]. intros a Ha. cbn in Ha.
             split; [apply (stack_dcli AI usp); lia| not_ivs]. }
    split. { eapply ASTAT_agree; [exact AG| | exact AS]. intros a [Ha|Ha].
             - unfold astat_app in Ha. split; [| not_ivs]. left. right; left.
               Ltac tryr2 lo hi := lazymatch goal with Hx : (lo <= _ < _) |- _ => idtac end;   (* [comment removed for export] *)
                 exists (lo, hi); split; [apply DRV_CI; unfold drv_img_ranges; cbn; tauto | cbn; lia].
               repeat match type of Ha with _ \/ _ => destruct Ha as [Ha|Ha] end;
                 first [ tryr2 0x65b710 0x65b718 | tryr2 0x67ba28 0x67ba30 | tryr2 0x67ba48 0x67ba58 
                       | tryr2 0x16a4a0 0x16a4a1 | tryr2 0xd4f90 0xd4f91 | tryr2 0xd1b58 0xd1b60
                       | tryr2 0x67bea8 0x67c300 | tryr2 0xd4708 0xd4710 | tryr2 0xd4620 0xd46b0 | tryr2 0xd4618 0xd4620 | tryr2 0xd4528 0xd4530
                       | tryr2 0xd5e10 0xd5e14 | tryr2 0xd4740 0xd4f48 | tryr2 0xd5eb0 0xd5eb8 ].
             - unfold astat_sh in Ha. split; [| rewrite ?shad_div in Ha; unfold ASHOFF in Ha; not_ivs]. destruct Ha as [Ha|[Ha|[Ha|[Ha|[Ha|[Ha|Ha]]]]]].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x22760 0x22780); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x22840 0x25300); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x22da0 0x246a0); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x246e0 0x24860); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x25340 0x25400); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x60ac80 0x65ac80); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0xd4740 0xd4f48); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity]. }
    split. { destruct SE as (flags & mode & e & wend & tail & Hc & HR). exists flags, mode, e, wend, tail. split; [| exact HR].
             eapply rw_cells_magree; [exact AG| exact Hc|]. intros a Ha. cbn in Ha.
             split; [apply (ci_drv AI usp DRV_CI LB RSTDERR (RSTDERR + 232)); [unfold drv_img_ranges; cbn; tauto| lia] | not_ivs]. }
    eapply rw_cells_magree; [exact AG| exact GU|]. intros a Ha. unfold ssp_guard in Ha. cbn in Ha.
    split; [apply (ci_drv AI usp DRV_CI LB 0x67b7f8 0x67b800); [unfold drv_img_ranges; cbn; tauto| unfold ssp_guard; lia] | not_ivs].
  Qed.

  Lemma ABASE2_of_ABASE : forall so mm, ABASE' so mm -> ABASE2 mm.
  Proof. intros so mm (ST & MI & FR & AS & SE & GU & _). repeat (split; [assumption|]). exact GU. Qed.

  (* [comment removed for export] *)
  Lemma free_return : forall (code : Z) (s : APS) RNG (bufp : AsanCtrl.aptr) (A cap : Z)
      x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (mm : amem),
    0 <= code <= COUNT_MAX ->
    AHEAP AI L RNG (aps_m s) [HB bufp A cap] mm ->
    atx_cellsR mm ->                                                                                                       (* [comment removed for export] *)
    ABASE2 mm -> stdout_file mm (aps_so s) -> RNGS' RNG -> aps_ok L s ->
    implMA RNG (afree_M bufp ;;; mret code) s RQEXIT
      (GST8 0x8c674 x1 t0 t1 t2 (Z_to_bv 64 code) (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm).
  Proof.
    ltac2:(KReplay.run1z (kr_t_AD_main_D ()) [] "#/c+p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000NS11g0027S12g003]S13Q10Q!sD$5AS14g005dS15g006BS16Q!s%1g006gS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>Q!s%ag007LQ!tY$88S1?!tP$!tH&@O1S1AQ1>O2Q14Q15Q!tL%BO1S1C!sc%8]S1D!sD'!tt$EO1S1FO1pB1!v2$Gg009?S1Hg009ZS1Ig00:6S1JfNO2Q1IfNg00:TO2O2g00<;S1Kp,2rcp,2AIp,1LfMg00=kS1LfNO1g00?TS1Mg00@4S1Ng00A_S1Og00CJS1PfLO1fKfJO3g00E5S1QQ1NO1O3f1O7g00EUS1Rf2!so$GFS1Sf3!s2$I=S1Tf4g00K0S1UfQO1!t_$LZS1Vp,6rng_fsp,3uspp,4RSTKp,1Lp,4argvp,2P0p,2P1p,6slack0!s/'1p,3RA0!s+$1fQO<g00NE!uY&1LfSO3p,5geoA'Q1HQ!v>$P1S1W!sI$!tj$QTS1X!tI%O1O2S1YQ!vm$S;S1Z!yn%SUS1[Q!sL,g00T2S1\Q!yt4!s%-?!s54?!s;'!s/%!xp$]O1S1^O1!s$GS1_O2!tR&3S1`!uH+TPQ!u91a!sA%Q1[!s<%Q!tz0?!zC+bO1S1cO1S1dO1S1eO2S1fg00V3S1g!s['!sR&h!s6$?Q1^O1S1iO1S1jO2S1kO2S1lQ!vJ'VPS1m!tD-!|f$nO2S1oQ1JO3S1pO2S1qO2S1rO2S1sO2!t|$YQ1sg00W0S1tQ10fUg00X\S1uQ!~P$Z>S1v!t1%Z^S1wfTO1Q1vg00\IS1xQ11Q10fXO3pB0000O5fVg00]jS1yg00_WS1zg00a6S1{fQg00bUS1|Q1=!vB+g00c;S1}!uj$!~b$~O1S20O2S21O2S22Q!sW&!xfA!w&+:O1S23!x=<2S24!sx%g00cYO2S25fPfOfN!s<%fWO2S26!s3&SO2fMfLfKfJfIfHfGfFfEfDfCfBfAf@p,2S8p,2S9p,3S10!s+$1f?f>f=f<OOf;!u34!zI/?!s;-?!u<1?!#4$$27!u=9S28!uJ19f:g00e?S2:Q1>O1S2;f9g00eaS2<g00gJS2=O1O7O6f0!xd%!xm$`Q1rQ!xh%YQ!xc$Q!x^$Q1wfX!xY$Q!xT+\!xT-ZQ1yQ1zQ1{fUQ22Q24Q25fTfSfR!vY&[O2S2>Q26fQ!v~%!vg7!v_:!v}&OOf?Q29f>Q2;f=Q2<Q!u:/!u1%HQ1aQ1q!u:&]!u:3\!u:2`!u:-^!u:,Y!u:,XfWfV!u:&_O2S2?Q2>fU!uR%!uB7!u::!uX&OOfCQ29fBQ2;fA!u:3!u1%HQ1lQ1p!u:&a!u:3`!u:2d!u:-b!u:,]!u:,\f[fZ!u:&cO2Q2?fY!uO%!u?7!u7:!uU&OOfGQ29fFQ2;fE!u73lQ1pfDQ1SfHO1!#7h$i1S2@Q2=fI!#5u,Q21O4!sF%jPS2A!sF$O2!s8%l1S2B!#9}&2S0p,2S1p,2S2p,2S3p,2S4p,2S5p,2S6p,2S7p,2J8fIO;!sh%m\S2Cp,3TID!s},oES2DfIO1g011;S2E!tC$g012^S2FQ1Mg014OS2Gg0161p,6canaryO1Q1QQ2GO1O3S2HO4O2!s$%!wf&f!wf3e!wf2i!wf-g!wf,b!wf,af`f_!wf&hO2S2I!s3&dO2f^f]!x/%!wz5!wp:!x8&OOfLQ29fKQ2;fJ!wp2!wY%K!wY6Q!wT%L!#8_$!wOYL!wO$Q!wJ+!ss'DfLO1Q!w@%LQ2FQ!vn1!tJ'M!tJ_M!tJ2!ss'DfM!tJ+M!tJ1!x8&j!x83i!x82m!x8-k!x8,f!x8,efdfc!x'&lO2S2JQ2Ifb!xP%!x97p!x19!xO&OOfPQ29fOQ2;fN!x13!vJ$OO2S2K!vM]P!vM2P!vM+P!vM+P!vM3!t;[Q!t;2Q!t;+Q!t;+Q!t;/!w`&n!w`3m!w`2q!w`-o!w`,j!w`,ifhfg!w`&pO2S2LQ2Jff!wx%!wh7p!w`9!w~&OOfTQ29fSQ2;fR!w`3!v;XSO;S2M!v>0T!v>+T!v>+T!v>1!sT-U!sT+U!sT+U!sT,!vj&r!vj3q!vj2u!vj-s!vj,n!vj,mflfk!vj&tO2S2NQ2Lfj!w&%!vr7!vj:!w0&OOfXQ29fWQ2;fV!vj3!uT'WO2S2O!uW&X!uW+X!uW/!sB$Y!sB+Y!sB'!uq&v!uq3u!uq2y!uq-w!uq,r!uq,qfpfo!uq&xO2Q2Nfn!v-%!uv7!un:!v4&OOf\Q29f[Q2;fZ!un3Df[!u?+\!u?'fWQ!#NinyO<Q1Hg017SS2Pfz!#Mt/193S2QQ1f!#LE02RO3!w0$!sV1Q2Qg019Pp,1LO1!sY2S!sY/!#I/@~!#FP&T!s,%UO1S2V!s;'WO1S2X!#IsH!s%%!#OX4cO1S2YO1S2ZO1!s$ES2[!u4M!tH2!tN/!s%G!#OK$2\!s,%]!t]9^O1S2_!sB7!sN1`!#K,0?!tc-!v<86Q!v4%a!t#Cb!v-$!zD-1Lfz!}5$g01;9S2cfz!zS&!}K&cfzg01<dS2d!s80>SS2e!s`'@BS2ffzO1!w3'!{,$Q1[Q1[g01AjS2gQ10g01COS2hQ1F!s4&kS2iQ1EO1S2jg01DUS2kg01E1S2lQ1FO1S2mg01EQS2n!|0&Q1Q!s@&oO4!#3B$\!wE%2Q2gQ1F!|G+O2O2S2p!xq&!uP$3RA0O2Q1IQ1hg01F0g01FPQ2m!t'&O2!{\%q!u?&{!}A$!u?%!t+$0Q!u5'Q2jQ2kQ!tn$G0S2rQ2nO1!ts'!tkC1!tk%sO3Q2cf{!~3%O2O2!#]/$!#B7&!s$/!#5`%{!#5`2z!#5`1~!#5`,|!#5`+w!#5`+vfuft!#5`%}O2S2!s3'yO2fsfr!#6%$!#5t4!#5j9!#62%OOfaQ29f`Q2;f_!#5j2Pf|!#3y/!#49+}!s>0!#3v+}Q2XQ!}x-}Q2`Q!{$8}!zX+}!z{3}Q!zv-}Q!zq&Q2ff}!zl+}!zl%!y@-}!y@+!xx+~!xx%!wx'~!wxI!sa%!uW:~!uW2~!uW<~!u9+~!uW3~!uW/~!uW/~!uW+~!uW4~!uW4p+01@!uZ0!s8&!u]C!zU%!sS$!zX3~!zX1p+01C!z[,p+01A!z^,{!z^,zfyfx!zQ%p+01BO2S2uQ2tfw!zy%!zb7!zZ:!zx&OOfeQ29fdQ2;fc!zZ4!tY&!wl7!tO$!wo1!s9&!wr9!u#&!w-%!s3$!wx2!sd&d!s62!w~+!sg%1!t9-!x+3!s;&!x/6C!x/4C!x/G!se+!u^5C!u^?C!u:/C!u^6C!u^2C!u^2C!u^/C!u^7C!u^8D!u^4D!u^C!ze,D!ze2!tW+!zh1G!zh1E!zh+p!{Q$!zk+~f}f|!zk,FO2S2vQ2uf{!{-%!zs7!zk:!{1&OOfiQ29fhQ2;fg!zk8E!wp5F!wp?F!wL/F!wp6F!wp2F!wp2F!wp/F!wp7F!wp8G!wp4G!wpE!sc+!uI?G!t}/G!uI6G!uI2G!uI2G!uI/G!uI7G!uI8H!uI4H!uIA!z9,H!z96G!z95K!z91I!z90D!z9+p!|-$!~k$!#4n$!zB'JO2S2wQ2vp+01@!z`%!zM7!zE:!zc&OOfmQ29flQ2;fk!zE8I!wg?J!wC/J!wg6J!wg2J!wg2J!wg/J!wg7J!wg8K!wg4K!wgC!u45!tx0K!u46K!u42K!u42K!u4/K!u47K!u48L!u44L!u4?!ys,L!ys6K!ys5O!ys1M!ys0H!ys0Gp!~6$!#5T$!ys'NO2S2xQ2!t-$Dp!zB1p!z/9!z#:!zE&OOfqQ29fpQ2;fo!z#1!w^4M!w:/N!w^6N!w^2N!w^2N!w^/N!w^7N!w^8O!w^4O!w^AH!sM,!ts4O!ts2O!ts2O!ts/O!ts7O!ts8P!ts4P!ts=!yQ,P!yQ6O!yQ5S!yQ1Q!yQ0L!yQ0Kp!}U$!#4l$!yQ'RO2S2yQ2xp+01Hp!yx1p!yeE!y]:!y{&OOfuQ29ftQ2;fs!#4^2!v'$Q!wQ6R!wQ2R!wQ2R!wQ/R!wQ7R!wQ8S!wQ4S!wQ?!ss'S!t]2S!t]2S!t]/S!t]7S!t]8T!t]4T!t];!y-,T!y-6S!y-5W!y-1U!y-0P!y-0Op!|o$!#4#$!y-'VO2S2zQ2yp+0!#6|%p!yU+p!yBQ!y::!yX&OOfyQ29fxQ2;fw!y:8U!wG2V!wG2V!wG/V!wG7V!wG8W!wG4W!wG=!sq'W!tK2W!tK/W!tK7W!tK8X!tK4X!tK9!xj,X!xj6W!xj5[!xj1Y!xj0T!xj0Sp!|;$!#3@$!xj'ZO2S2{Q2zp+01!#5E%!y9+p!x~U!xm8p!y<3OOf}Q29f|Q2;f{!xv8Y!wA2Z!wA/Z!wA7Z!wA8[!wA4[!wA;!t9'[!t9/[!t97[!t98\!t94\!t97!xR,\!xR6[!xR5_!xR1]!xR0X!xR0Wp!{g$!~d%!xR'^O2S2|Q2!y&%p!xy1p!xfU!xR<!x|3O!sz$BQ29p+01AQ2;p!#N{$!x^1!w;$]!w;/^!w;7^!w;8_!w;4_!w;7g01GO!vn'!w=6^!w=5b!w=1`!w=0[!w=0Zp+01Yp!}m%!w='aO2S2}!s6,]O2S2~p!wl1p!wYZ!wJ<!}W3OOS3!uE$E!wM&D!wM&C!wM,g01IES31Q2!tw$_g01JnS3!zh-`!vQ6_!vQ5c!vQ'S33!vT%aQ1yf0O6i203ms'pB0120Q!t`Bg01L5S34Q1B!$<c&?!#m20!#m>1!#k_18O1S35O1S36O1S37O1S3!$7M,S39!#ka33:g01LXS3;Q1BQ3:O2O3S3<g01MKg01N7S3=Q34Q1A!#m2&@O1S3>O1Q3;!s<&!s}$2O3!sN,!tS%?!sI&3?!sD+5!#p[$3@Q1JQ3;Q!s/$!tB%AO4S3!un%!u>$CQ1zg01NcS3DQ1>Q!s+@g01OP!$9n$3Eg01P=S3FQ1>!xy%2Q3EO4Q!s8+RO2S3G!s;2XO2S3H!s{'E!s?,J!sf&S3I!sV'Q24O2S3J!tW1!sZ-N!sZ+K!s;,VO2S3L!sT3!{$$!sU+MO4!tc/[O2S3N!ul7!t;-P!sd+O!tm'~O2S3P!t942S9!sR+Q!t6/ZO2S3R!t0<L!s\+S!s;,TO2S3T!sT6H!sT+UO4S3V!uI$2;!x0=!sb-Q!sb+W!uB'}O2!u?68!sO+X!w\,5O2S3Y!t'<M!xx4U!t&5+01I!sN&O4S3Z!t+,2O2S3[!u7BO!tf+\Q!wH63S10!sH+]!tY/YO2S3^!s~<K!s\+_!s;,SO2S3`!sT6G!sT+aO4!s$%p!#SV+!#z20?Q2!}#$b!~s,cO2S3dp!#64;P_S3eQ1DQ1CO1S3f!tG$CQ3<O2S3gO2Q1ZQ3fg01Q9S3hQ2=Q2!z7$gO3dQ3eg01R;S3ig01R[S3jO2S3k!sZ$ig01S;S3lQ3<O1Q3j!sW%Q1Dg01T;S3mg01T[S3nQ10O2S3oO1S3pQ3FQ3og01UGS3qQ!sD$Q3BQ3CO!}_$r!ta&pg01UgS3s!t,&rO3dg01VXS3tQ!$Ti%1X?S3uQ32Q1z!zq=!s+%aQ3`!yh&^Q3_O4Q!~r,\!wT,WO2S3vQ!~;%S3w!s@,\O2S3x!s{1!{_+|O2S3yQ!}`%NQ3ZO4S3zO4S3{!|]C!#53$S3|!sr&!#<{'bO2S3!|`$!|E$!|:+KQ3LQ3IO4S3~O4S40Q!{P3!#3b%f0O2S41Q!z{%RQ!~=%!yu%FQ!yK%E!yK&D!#A$,2i211tpB0121g01YGQ3=Q2~g01YoS42Q3@Q1=Q3AO3O3S43!sA%ZZS44Q1>Q43!zx'[p!#D9$JO2S45O2S46Q2~Q!sM4Q2iQ1=Q2~O2!#9Y$2Q46g01[8Q2~Q3@!t9$g01\b!sw,O6g01^QQ10!vR+O1Q4!#ET$g01^n!s0$O1O6O6O5g01_OS47g01_kS48!s[+Q1[Q3cQ3C!#Fu$>Q1Z!vX$!}44?Q!}+-49O2S4:O3i221b!vH$2!{b$>Q4:O2g01`IS4;!vE$d!sq&!t1$3S4<g01`n!tC+6!t@%Q4<Q4:Q1>eO3Q!#@u'`Q!#@p-a!#@p5`!#@p4d!#DC0b!#@m%!#@f$S4=!y<'!zX-!yZ9y!yP2S4>!ySBQ!#AG2!$,q-?!#A>36!#Ak3?!s89!$TR=!s$0S4?!s95@Q!#Ah$4@!wG%Ag01bV!#A`,7!#AX-!sh$!#A:,?Q3>!sn%BQ!$THA!uN=!$1k$!sm%CO1!s$?S4DQ3;Q4BQ4D!t~%EO2S4FQ3C!#5<3!#4L%!z2$S4GQ3z!#=T$4>O4S4H!wq%!{/5!u46!u=/iO1S4I!tp?!~/$K!#3E9S4LQ3eQ!#9`'4AO2S4M!#9`&Q!#9[$3dO2Q4MO3dQ!#9F&Q3lQ4A!#9A-!#8|&Q!#8w'!u~$O4O2S4N!#8w&Q3s!s^%4N!#8r$cBQ!#8d8!vN+<O2!vK0!vH%!}g+42Q4BQ1=Q4E!#5:$O!ub:O2!t8,!w6'!sSE4LO2Q!#:d&Q!#:_JUQ3T!#:_%RQ3S!#:_/OQ3H!#:R&4PQ41!sa1!#9Q3_O2O2S4Q!#:O%xQ!#9@$R!#D'D`!#Bt,!sv,cO2S4S!#:I4\Q3vQ3_!#GO$!#3g1WQ4Q!#3g%!#;w$O4S4T!wR%G!vd&F!vd&!$VI-2!#:7$!#6/$f0O5g01dkQ!vh;4PQ4GQ!uQ'!t/+f0!t-<i231y!t3$3Q4OQ4Kg01fRQ3cQ4J!}N$EQ3e!zK$JO2O5O4O5Q47g01h8!#7]'4=Q4Lg01i^!#7T$!s<%!#QK+33p!#7w$vQ11Q12!u/$H!{6$mQ3mg01kOS4UQ2lQ3mQ10!#Ay$4VO1O2!s2&Wg01m7S4Xf2O1Q4Xp+01eO1O3g01neS4Y!$m\0p+01dQ4:!#Uk'!x+,fO2S4ZQ3}p!#U@@!#U#;!#l4&L!tR&Q1MQ1NQ1OQ!sa%cO!sM$b!uj$O3Q!$nR'!sC$!$/|,p!#{H$Lf2O1f1f0ONO2S4[!#:Y$i244RNG!#TO$4i252!#T[%5!#;5$Q1y!w;$20Z!uq/5DFREE!uy'`!uy/p+0!#@3$!#Xk$Q3}Q2|Q2|p!#XOc!vIBp!#c$>a!v]3_!v7%^p+01]O3S4\!v`1_!sD,!vj2Bg022LS4]Q1ZQ1NQ4\Q4\O3g022fS4^!s9&!ss+!{>$NQ4\O2O3fcQ48Q10Q21!s+$@!{C&E!t2-f0O4i261z!wN$6fg!#CQ&2O2S4_g023=S4`Q21g024fS4a!$r3%Q!$oc%!$GWL!s%A?!s%:6Q2!$qpI!s$?S4bQ!$t>'O!$Cc$!s5'!u:~!u:%!$IDD!s$D2S4cO2S4dg026QS4eQ1hQ1jO2S4fg0279S4gQ1JQ1hO2S4h!uV$J!sG$Q!s?&k!#c/&!s+%S4i!sK'!sY$jg027US4kg0281S4l!t/%f1!#Ea&i272Ha!y<$7S4mQ4jQ4k!si'!t'/!sF$ng028US4o!y~%Q1nO2S4p!sV%!z:&2!sd'!sB$q!s4'oO2S4r!tz1sQ!uh&\!$s<$4tO2S4uQ!u`+4t!u`,gQ1h!s7$S4v!uk3w!u-&!uV%4t!uV,!uP'x!uP0!sh0!sF$yp-0!#7u$Q1Mg029FS4zg02:2S4{g02:^S4|Q10g02;GS4}!}0$r!s%'nO!zK$~O1S50O2S51Q!sT$Q!sO,n!x]$52!s9'nO2O3S53!~S$<0S54O2Q1QQ4z!~O$2l!s0$g02<\S55!tH%=:S56Q10O1f1Q!s;+XS57Q10f2O2S58f2Q!sJ&O4O4g02>6S59!s7$g02>TS5:g02?8S5;!s;'?cS5<Q1vQ1vg02@BS5=g02@bS5>Q!sL&Q!sG'Q!sB$AFS5?!sB;jS5@!ti%BUS5A!u}$bO2S5Bg02C8S5Cg02C_S5D!w4$@O2S5E!ty$DBS5FO7g02DbS5G!t/7f4O6S5HO7Q2:Q1vO1Q5:!sN7Q!tn9Q!ti'EFS5IQ10Q!tT&7O2S5JQ!t}%1eO2S5KO3Q!tz$EiS5L!sR$!sD%hO2S5MQ15Q1iO1O3S5NO4Q5FO7S5O!tf_Q!ta&E!t8'!#4p92W!#3L-S5P!s,%QO2S5R!u+$Q5J!ta&!t^,>!t^V!tU%JO2S5S!s}$!to%!vG'2!{S$TO3S5U!t>'!swAUg02FLS5VQ!vq&MQ1=O3S5W!sf&O7O8O8O8g02G3!sp,=O2S5Xg02GUf0f2Q3eQ3ig02HGS5Y!#K7%!s6$gf!{p$Q5YO3dg02IS!u9%f1O3O4S5Zi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1pB012;i2<4__x!#Fi$<i2=4__p!sB%=!#3H,HQ1IQ4bf1O2!t[$1IQ1[f1!yo&[Q1k!s;+3Q5Q!sL'H!#6'&[f3!vz&\!#5W$5\Q4v!#tD+!s+212;!s+$<!s+$=f0Q4c!#;O+!#7>$f6p,5USPHI!s-%LOO6i2>7__arith!uc$>i2?7__sat49!s7$?i2@!s7%50!s7$@i2A!s7&1!s7$Ai2B!s7&2!s7$Bi2C!s7&3!s7$Ci2D1H!s1$DO2S5]O6p,3BOT!#@T/1!$y^0Qf0g02J2S5^!ul%0126Q!#@4+4dQ4fQ4iQ4mQ4nQ4pQ4sp-0!wI-!#6H$!#6F&!#6+$Q58f1!#5u+S5_Q!#5q%!}d<!|C:H!|]Y!|L11_O2O3g02K`S5`!#48&!%2T%2S5a!|a+!#5a85O6S5bO7!~C/!tM@J!#4~$LGS5c!t^-aQ!}y%d!#3}+2UO1S5!zl$fO3!}Q'8Q5XQ5Z!|H%!|<%!|3%!|'%!{{%!{s%i2E4__p!x$%E!wa1Hf!#Mj&10Q1[f!v$%f1O3f3!#`|$If1Q2QQ1[f2!{n$Q5e!{c0!{W2!s+$Ef0!#F;Z?!s%Q!$iO&!s$]!$k/05gQ1qO2S5hQ1Y!#B8&!#JM+!%<2%O5!}Z%!}O%!}D%!}9%!|j%!|Q4Q21Q!|M%eQ4_Q5]O6!#d9%25O!#dD&2|O2!}?3!#JI$4SO2f0!}2,8!$$i&!sL%f0Q21!}PX0Q1MQ4zQ4{!#A[%!#Ad14~O2S5iQ53O3O3Q!#AO8!~/'!s+%!#AK%2Q!#A@$3O2S5jO4!~K/!~H[!|_@BQ5C!}n'bO2S5k!#>G'lQ5b!#@4E!tD:!~O96O6!~@F!#>{,!zp%6Q!$nS+S5mO2!ts+n!#A~`!#3G&kQ5RO3S5o!tL$a!#?`3!u%Fd!#3j'O8!#3nHi2F4__x3!s4$F!#<q%!#3t5!#<},2O2f3O2Q1Hf5!#3k$!v+$!#<y&4!#<y$!sH$If3!s9%!#<u$p!#<hGF!#4=2IQ!#VV$gO2!#=%5!s@$f4p!$VE$!#='%8!~DD!};%21O2e!}a&3}O2Q4`!s?%!}AAQ4uQ4wQ4xQ4y!v:$!#;n2!|O$1O2S5q!|AxS!#Et/S5rQ!zD1!sz:r!y\EVQ!#Ds/!yZA!y-,1Jf0!x`%0!x}+!s?'1O2Q4gf1!#B[212;!#c-$ip!$-[$!w{@B!s+$C!x/%O2O6!#75'!#6w$49!t\$IQ5e!#6o-!x6A!x#4!#5?$!wz,!vM@f!#3-+49O2S5s!#?R'!vT9!tm%!sS&tf0!ug@DQ5t!zZ'4:O2S5uQ4`Q49!z[P!uWC!z<]s!#KrHs!yj2!v:=!#I/&49!#H}$49!yH&!vGB!y00S5vO2S5w!y-1g02LjS5x!#Ae$f0g02MCS5yO3O1!y@hg02NnS5z!vlVsQ5`!#Qa3!#tf4!#BF,!#tm?5{!#:9'O6!w3=Z!v:&5{O3g02ORS5|!}P%!zUEx!se-!va$eQ5uQ!w:-!#A;%!#Eq$mf0Q1nO2Q1JO3!w38o!sW$n!#^3'21O2Q!#^3+m!sE'S5}O2S5~!#95-!wq5g02OoS60!s{+!t~+1n!%To$61O1S62!s<&21Q1[g02PPS63Q1ng02PmS64!tD+65O2Q5}O2O3!tB%g02QJS66!t0+!#_C%!sS$7Q1HQ5~Q4gQ5}!s:$!#5I&g02R1S68!s]0!ta$2S69Q1H!s7&5}!v$%5}!$+^%!se,XS6:!se+61!u8&65!vz&!sM&S>S6;!sM55}Q21!sM'Q47g02SdS6<!u_,=eQ6=Q60!#bw,Q!vF'!s:'[Q!vD$Q64!#cE-6>O2Q1o!vB,Q66!sl0!v5$4r!uY$o!v50Q68!sP0!v$-1o!y&&o!v$0Q6:!sX0!u~+>!u~-Q6;!sK81!#eM%!v#-Q6<!uB0?eQ6?!#A30!#HC/g02UMS6@Q!#cS&V9S6A!s1&!#IP$}!#Q6&6BQ!#cn2!s%$50!}d$6CO1S6D!s2%EO2O3!#I</6DO2S6F!s:1CO2Q!t=$Q6BQ5iO3!s$%Q!t_'!t?,6EO!|Y$!s<$!sY+6F!t4+51Q52!se&4{Q5!#JG$O2O2S6G!#K$%6G!#JW+!#JY:!s+%7Q10f4O2!#Ja'5O2O4f6Q!#Je&!#K456!sQ&6!sQ'!#eM+!#ApC!s=:!#7'V!#6}$!xl$HQ5`Q5S!#6B'S6I!#HSI!#L1$8O2S6J!sk$I!y&%WCS6K!wC$H!sK'?Q1bO1S6L!xa$!s;&9O2S6M!#V$-!#JuB:!#=TXVQ6H!#J~3!#Db^!su+!u+^!w,LI!vi$J!#Yf$6N!w0+Q!w'3c!v{%J!vp~!vp'CQ6N!vp4!sr]!wd5rO8!u4F!x2:l!#Rj:8O6!u#b6M!|=0!usao!us$!#k;4!z?C!}f/8!s$/!#_QKFi2G4__x4!s4$Gi2H4__x5!s4$Hi2I4__x!$>b$I!#S'%!#8m761Q!#A}&S6O!#ED%2!#;{'f6O2f4!#;k-7!#M=+2!#M=$2!#;c1!sl&Q5!#<j+f7!#Sg$!sm+!#A_$5p!#Am,f5!#Ss0!#Tn+6O2f:!#l[$10f8Q1JO3!#Tj%8!#Tj$7!sD+7!#<?,!s+J!#T{6G!s+$H!s+$I!#U5$!#j}$6>Q65Q1o!#U'2Q5}f6f;f<f@fAf}!#U-'!#Ek$>!#@_+!#CV$Pei2J3H1!#jl$Ji2K3H1!#FE$Ki2L2H!xe%Li2M2H!xw%Mi2N2H7!s2$Ni2O2H6!s2$Oi2P2H!#a\$Pi2Q2H4!s2$Qi2R2H!#kS$Ri2S2H!#Qe$Si2T2H!tG%Ti2U2H!tF%U!s+$!#Ks:DQ6P!#b-'p,6UF_ff0p,3UF0fN!#Gl/4gf0!$#'%!#KnG!#W45!#W&DO!|zJUQ5VQ!#wO'!#UuGI!#hk%eO2!#qh$4g!#q}$20O2S6Q!$%W2;f!#EA%!#px&!#UnADQ4g!vI$k!#ey-!$1R/Pp!$3>$!#p%0!#ge/!#K`&g02Wfp!$:,$!%GS-!#g;4!sd/fR!w]b!#57B!#[3-6R!w<Gf0f!v~$S!vs'!u#/1!vpC!uCE!uF6_!uFJ!#qv'!#pM$d!#=8$3!#{`0!#pi1K!#=_&3S6TO!#Y\@!#8'-!tz'!zD&2QQ6Qf!$q{%!s7&5[!s7%S6U!zG$!#4o'!zG'!#m~06V!v[AO8!zC'f|Oo!us&!$@T14WQ!$@#/fO1O3Q!$?z6e!$?z8gO2S6WQ4Sp!$<p@!$<W;!$nC$!$?z%f!$?z4d!$;h$cp!$pU$!$;K+S6!u$$d!$<91I!$?}1!%S2%2!$T%/hO3S6Yf3Q1yf1O6!~S-!s+%4!s+$5f0!vN,4[!vQ03!vQT!vDq!us>3O1f2f1ON!uq&3Q6Yf4Q1yf2!%x-$!u:'5!u:+h!u:<h!xe9jO2S6ZQ4Zp+01!si$!$Bf8!uG<!%+g&!t3$i!xe5g!uG%fp+01e!xe1[!sF$!up2LQ1Lf6O1f5f4ONQ1Hg02YJS6\!t-$f6O2g02ZmS6]Q!$O5$!s/~!s/JG!s%$!$Jk$2fE!$x_$!w5/!&,J$!w;+2;O2S6^!s6,7O2f<f;f:f9f8f7f6f5p!#i;&h!vC$!va,p+01d!wU9f4f3!yG$Op!$wX$2[GQ4:O1S6!$F0$Q2;f0!$N8,!$|7$AQ2=!#8$$`!s6$@!s6$!#:=-4_O4S6a!wS%\jS6b!yv$g02^_!z$,O2S6cg02`MS6dp+028!xz228!xQ$27p+026!xz/O2S6eQ4!tt$]f0O6!t9%b9S6f!t/$!sB-4Q!&<^3FQ1LfGO1Q6ef0O7O!%7&'i2V2m!$Kz$VO2i2W2t!#HA$WO2i2X2t!#H]$XO2i2Y2t!#Hy$YO2i2Z2t!#=V$ZO2i2[2a7!s4$[O2i2\2a!sl%\O2i2]2a!sl%]O2i2^2a!sl%^O2i2_2a!sl%_O2i2`2a!#BQ$`O2i2a2a!#gO$aO2i2b2a!$@b$bO2i2c2t!sP%cO2i2d2t!sP%dO2i2e2t!sP%e!#5j'7!#5j/lO3f8Q1yf6O6f0Q!|H%kf8O2Q!|C~!|CaH!|CE>O2S6g!s6,:!|C9l!ud$p+01j!|R3!|CFbQ!|9%a!|98!|/%!{o$Q!{j&Q6cQ!{T%;!{T3;!{T%:p+029!{T3h!{8&`!{T&Q!{O1`!{O9IQ1LfJO1Q6h!{O1!{I'!{C'!{='!{7'!{1'!{''!z}'!zw'!zq'!zk'!ze'!z_'!zY'!zS'!zM'!zG+!yp~!ypaI!ypE?O2Q6^!yc7m!yh=!ycFc!yc&b!ycU<!yc3<!yc%;!{`%!yc2i!yL&a!yc9a!yc9JQ1LfKO1Q6i!yc~!ycT!#5&%;!#5&-20O3f<Q1yf:!#A0$!y~~!y~ZK!y~EAO2S6j!s6,=!#4p8op+01n!z=8!z3Fe!z3&d!z3U>!z33>!z3%!t{$<!z33k!yt&c!z39c!z39LQ1LfMO1Q6k!z3~!z3N!y_~!y_YL!y_6@!y_1BO2Q6g!yR620!yW=!yRFf!yR&e!yRU?!yR3?!yR%>!{O%!yR2l!y;&d!yR9d!yR9MQ!&YH$Q6l!yR~!yRL!#4W%?!#4W/4O3f@Q1yf>!#4W~!#4WG!ym1N!ym6B!ym1DO2S6m!s6,@!#4N722p+021!z+8!yzFh!yz&g!yzUA!yz3A!yz%@!z-%!yz2n!yc&f!yz9f!yz9OQ1LfPO1Q6n!yz~!yzF!yN~!yNPO!yN6Cf?!yN/EO2Q6j!yA73!yF=!yAFi!yA&h!yAUB!yA3B!yA%A!{>%!yA2o!y&&g!yA9g!yA9PQ1LfQO1Q6o!yA~!yAD!#45%C!#45/8O3fDQ1yfB!#45~!#45>!y\1Q!y\6EfA!y\/GO2S6p!s6,C!#4+8!s'$4!ys8!yiFk!yi&j!yiUD!yi3D!yi%C!yu%!yi2q!yR&i!yi9i!yi9RQ1LfSO1Q6q!yi~!yi>!y=~!y=GR!y=6FfBf!%-x+2HO2Q6m!y076!y5=!y0Fl!y0&k!y0UE!y03E!y0%D!y5$!y03r!xq&j!y09j!y09SQ1LfTO1Q6r!y0~!y0<!#3k%G!#3k/<O3fHQ1yfF!#3k~!#3k5!yK1T!yK6HfDf@!yK,JO2S6s!s6,F!#3b88p!#b|'!yb3!yXFn!yX&m!yXUG!yX3G!yX%F!yd%!yX2t!yA&l!yX9l!yX9UQ1LfVO1Q6t!yX~!yX6!y+~!y+>U!y+6IfEf!&/z+2KO2Q6pf=!xw59!x|=!xwFo!xw&n!xwUH!xw3H!xw%G!x|$!xw3u!x`&m!xw9m!xw9VQ1LfWO1Q6u!xw~!xw4!#3I%K!#3I/@O3fLQ1yfJ!#3I~!#3I+!y:1W!y:6KfGfC!y:,MO2S6v!s6,IO2f?!yG5!#_~$!yQ8!yGE21!yG%20!yGUJ!yG3J!yG%Ip!yS$!yG2w!y0&o!yG9o!yG9XQ1LfYO1Q6w!yG~!yG-!xs~!xs5X!xs6LfHfD!xc,NO2Q6sf@f<!xf3<!xk=!xfF2!xf&1!xfUK!xf3K!xf%J!xk$!xf3x!xO%20!xf8!s=$!xf6YQ1LfZO1Q6x!xf~!xf+!#3#%O!#3#/DO3fPQ1yfN!#3#~!y%2Z!y%6NfJfF!y%,PO2S6y!s6,LO2fBf>!y63!#^=$p!y@7!y6F4!y6&3!y6UM!y63M!y6%Lp!yB$!y62z!xw&2!y692!y69[Q1Lf\O1Q6z!y6~_!~n{!xb1[!xb6OfKfG!xR,QO2Q6vfCf?f;!xU1?!xZ=!xUF5!xU&4!xUUN!xU3N!xU%M!xZ$!xU3{!x>&3!xU93!xU9\Q1Lf]O1Q6{!xU~_!~]&S!~]0HO3fTQ1yfR!~]w!xp1]!xp6QfMf!&@<+2SO2S6!&U0+2OO2!#Wm$!x}1!#\T$p!y/7!x}F7!x}&6!x}UP!x}3P!x}%!s~$N!x}3}!xf&5!x}95!x}9^Q1Lf_O1Q6}!x}y!xQ~^!xQ6RfNfJ!xA,TO2Q6y!#Vt$f:!xD/B!xI=!xDF8!xD&7!xDUQ!xD3Q!xD%!s2$O!xD3~!x,&6!xD96!xD9_Q1Lf`O1Q6~!xDw!~;&W!~;0LO3fXQ1yfV!~;n!x_1`!x_6TfPfL!x_,VO2S70!s6,RO2!#V=$f<!xl/!#Zk$p!xv7!xlF:!xl&9!xlUS!xl3S!xl%Rp!xx$!xl171!xU&8!xl98!xl9aQ1LfbO1Q71!xlq!x@ua!x@6UfQf!&JZ+2WO2Q6|!#UD$f=f9!x3,E!x8=!x3F;!x3&:!x3UT!x33T!x3%S!x8$!x332!wt&9!x399!x39bQ1LfcO1Q72!x3o!}q&[!}q0PO3f\Q1yfZ!}qe!xN1c!xN6WfSfO!xN,YO2S73!s6,UO2!#Te$f?f;!x[,!#Y&$p!xe7!x[F=!x[&<!x[UV!x[3V!x[%Up!xg$!x[24!xD&;!x[9;!x[9dQ1LfeO1Q74!x[i!x/ld!x/6XfTfP!ww,ZO2Q70!#Sl$!#6f%!wz&H!x#=!wzF>!wz&=!wzUW!wz3W!wz%V!x#$!wz35!wc&<!wz9<!wz9eQ1LffO1Q75!wzg!}O&_!}O0TO3f`Q1yf^!}O\!x=1f!x=6ZfV!'Tx&p+02\O2S76!s6,XO2!#S5$!#Az%!xJ&!#WA$p!xT7!xJF@!xJ&?!xJUY!xJ3Y!xJ%Xp!xV$!xJ27!x3&>!xJ9>!xJ9gQ1LfhO1Q77!xJa!wvcg!wv6[fWfS!wf,]O2Q73!#R<$!#63'!wi$K!wn=!wiFA!wi&@!wiUZ!wi3Z!wi%Y!wn$!wi38!wR&?!wi9?!wi9hQ1LfiO1Q78!wi_!},&c!},0XO3fdQ1yfb!},S!x+1i!x+6]fYf!&Y0+2_O2S79!s6,[O2!#Q]$!#@}'!x9$!#UX$p!xC7!x9FC!x9&B!x9U\!x93\!x9%[p!xE$!x92:!wz&A!x99A!x99jQ1LfkO1Q7:!x9Y!weZj!we6^fZ!'aI&p+02`O2Q76!#Pd$!#5X+p+02N!w]=!wXFD!wX&C!wXU]!wX3]!wX%\!w]$!wX3;!wA&B!wX9B!wX9kQ1LflO1Q7;!wXW!|c&g!|c0\O3fhQ1yff!|cJ!ws1l!ws6`f\f!&^M+2bO2S7<!s6,^O2!#P,$!#@$+p!#So'p!x27!x$FF!x$&E!x$U_!x$3!&,0$2^p!x4$!x$2=!wi&D!x$9D!x$9mQ1LfnO1Q7=!x$Q!wTQm!wT6af]fY!wD,cO2Q79!#O4$!#4}+p+02Q!wL=!wG95!wG/G!wG&F!wGU`!wG3`!wG%!sv$^!wG3>!w0&E!wG9E!wG9nQ1LfoO1Q7>!wGO!|A&k!|A0`O3flQ1yfj!|AA!wb1o!wb6cf_f[!wb,eO2S7?!s6,aO2!#NU$!#?'+p!#R-'p!wy7!wo97!wo/I!wo&H!woUb!wo3b!wo%a!v4&!wo1@!wX&G!wo9G!wo9pQ1LfqO1Q7@!woI!wCHp!wC6df`f\!w3,fO2Q7<!#M\$!#4J+p+02T!w;=!w698f4!w6,J!w6&I!w6Uc!w63!&>1$2b!w;$!w63A!vw&H!w69H!w69qQ1LfrO1Q7A!w6G!{w&o!{w0dO3fpQ1yfn!{w8!wQ1r!wQ6ffbf!$vi,hO2S7B!s6,dO2!#L}$!#>-+p!#PE'p!wh7!w^9:f6!w^,L!w^&K!w^Ue!w^3e!w^%!w{%!w^3C!wG&J!w^9J!w^9sQ1LftO1Q7C!w^A!w2?s!w26gfc!'uP&p+02iO2Q7?!#L+$!#3o+p+02W!w&=!v}9;f7f3!v}'M!v}&L!v}Uf!v}3f!v}%e!w&$!v}3D!vf&K!v}9K!v}9tQ1LfuO1Q7D!v}?!{U&s!{U0hO3ftQ1yfr!{U/!w@1u!w@6ifefa!w@,kO2S7!'=7+2gO2!#KM$!#=1+p!#N\'p!wW7!wM9=f9f5!wM'O!wM&N!wMUh!wM3h!wM%gp!wY$!wM2F!w6&M!wM9M!wM9vQ1LfwO1Q7F!wM9!vy6v!vy6jfffb!vi,lO2Q7B!#JT$!#3<+p+02Z!vq=!vl9!#YR$2!vl%P!vl&O!vlUi!vl3i!vl%h!vq$!vl3G!vU&N!vl9N!vl9wQ1LfxO1Q7G!vl7!{3&w!{30lO3fxQ1yfv!{3%!w/-x!w/6lfhfd!w/,nO2S7H!s6,jO2!#Iu$!#<4+p!#Ls'p!wF7!w<9!#c6$4!w<%R!w<&Q!w<Uk!w<3k!w<%jp!wH$!w<2I!v}&P!w<9P!w<9yQ1LfzO1Q7I!w<1!vh,y!vh6mfife!vX,oO2Q7E!#H|$!~a,p+02]!v`=!v[9!#WG%!v[%S!v[&RQ2;f1!v[3!%2v$1!tz%!%2s$1!%2s2!vw8l!vw3l!vw%k!v|$!vw3J!v`&Qf1!vw7Qf1!vw7zQ1Lf{O1Q7Jf1!vw,!{,&{!{,/30O3f|Q1yfz!{,%!w=${!w=6ofkf!%,w+3!uq$!wJ'mO2!#Ha$!#;S+p!#KN'p!wQ7!wG9!#`}%!wG%U!wG&TQ2;f3!wG048!&_A%!tr2pflfh!tr,2O2Q7H!#F-$!|h,p+02`!tm=!th9!#Sv%!th%V!th&UQ2;f4!th,!%EG%!y2%5O2S7K!y5,5!y5G30!y5230!y5%op+02n!y53L!xv&Uf5!y57Uf5!y57~!%?v%@O1Q7Lf5!y8'S7MO!'iT0!y>-4O3S7Np!'i9%!%D}+i2f3ms!%7n$f!ut,4!|$/4!|$Ho!|$3o!uq%np!yx$!uq2O!uZ&Tf4!uq7Tf4!uq7}Q1Lf~O1Q7Of4!|$/HQ7KQ7M!ut/!ud,!z$6rfnf!%${+34O2S7!#sJ+30O2!#Hj$!#<7+p!#KF'p!z?7!z59!#`1%!z5%X!z5&WQ2;f6!{w-6f!+5x&7!w=/8!z0H3!z033!w=$32!~D%!w=2Q!v~&Xf8!w=7Xf8!w=6p+01B!z3&CO1Q7Qf8!wC'!t},9!t}H4!t}34!t}%3!~O%!t}2R!tf&Yf9!t}7Yf9!t}:C!t}&DO1Q7Rf9!t}%!y5,D!|'08!&d$$E!yB9vfrfn!y2,8O2S7SQ7P!#B[$!y:,p+02fp!#H~'p+02c!yL-!y89!#O=%!y8%\!y8&[Q2;f:!y83!w+$;!w+H7!w+37!w+%6p+035!w+3T!vm&\f<!w+7\f<!w+:F!w+&GO1Q7Tf<!w+'!t`6!%GU23!%GU$37!te$!t`3U!tI&]f=!t`7]f=!t`:G!t`&HO1Q7Uf=O7O!'iE0!xd-<!xd%I!xd9zfvfr!xd,<O2S7VQ7Sfn!xf1p!#B4'p!#FT'!xx-!xd9!#Hg%!xd%`!xd&_Q2;f>!xd2!vg4:!vg3:!vg%9!{/&!vg/!vM&_f?!vd7`f@!vd:!%Tq&KO1!tD&!%D-23!%D-$3:!tI$!tD1f@!w<%!t>3afA!t>:K!t>&L!t>+!%>a23!%>a$3;!uh%!t>1AO7!xR,L!xR0@!xR%M!xR9~fzf!$^}+3@O2Q7V!#8j$!xQ,p!#:b'p+02lp!#Cs'!xc%!xO9!#N:%!xO%d!xO&cQ2;fB!xO3!vB0cfC!vB:N!vB&O!vB+!%4D23!%4D$3>p+03!%4D1fDO7g02d2S7WQ10Q4_Q!&q<&fF!#3Y,f0O!%OH$6f9Q21!%gC$!sM%!&q`-!+N?$!sq/!zf4!%$s23!%$s$3A!w]&!tl00p+02gfG!'2v%6f6!tK+!t#4!%0723!%07$3@!uy%!{g1!$|l$ffFO6!t}1!w<%!tG%hfH!ul+3!tG,!w_&!si%gfGO4g02dNQ1>Q6_Q4:g02djQ49Q5v!&}Y%!'KX$O4Q1!'6C$:Q6_O3!tG$!s4$1>!zf,T!zf0H!zf%U!zf8p!&x%&Cf~!zl,H!#I8,3DO2!#4`$!zz,p!#8>'p+034p!#<S'p+03!$yl:!#:i%!zv%l!v=%kQ!+TC2!vJ$2g02fR!zg43E!zg%3F!%^m33!%#{$3Cp!x}$!wp-S7Xp!#6A&gO8g02hFQ13g02hbQ7XO1O2Q7WQ2l!sV$!xw&!$zx23!$zx$3D!t2$!xw3!sa'!ye+f0!xI&kfKO6i2g1l!uN$gf!s`+g02jKS7Y!t'$!t%,!sE'f0O5!z`1!s?&!t#&jfJ!z5%!u-1F!u-3F!u-%!t0%!u-:!~q7V!~q&WO1f0fLO!%Zd$gf6!tV+!u1%F!t+,!u1+1!u1$!s|7U!s|&VO1!sT+KO7g02l@g02n7S7Z!ug6O4S7[!yL%Lg02o_S7\!v6:lfLf1f4O8Q10g031Rf0O1g033AS7]Q1!&^M4!':r7!'9&6!+GM$S7!&}<%S7_O1S7`O1S7!+DY/S7b!s3/c!&MJ+1[Q7c!&_s527O1S7dO1S7e!sa+2S7fO!&N:,!&D}4!u32?!sA:d!tk/!tf,g!s,%h!s6'i!sA,j!u%1j!'>y&O2S7k!tb$!wl8f2O5S7lf!&$n&7c!&%~+!uB%g033[S7m!y//3uspp,6DRV_CI!ys,c!wl7!ue1!w='S7!&yd$7o!uX1pf3g035ES7q!&C\$!+SH$O2S7rQ4g!s4%Q1\Q5P!uR%sQ7]Q1ZQ4VQ3q!%t\%!+M|;!&IL-?Q!x#'S7t!s,%uO!w814S7v!s|,7cQ7pO4S7wO3S7x!tF6!tC/!wb/y!t]4!tN%h!t>1S7zO4S7{Q!t0%|!t0B!uM3!s2:6LO1S7}!t/%~O1S8!&A0$8!s'$2!tQ1!tW&83Q1[Q83!t>&!'DC$S84O2O4S85!to%86!toF!&MX-?Q!t=,S8!+rm/S88!t@$8Q84O2S89O4S8:!t6&;!t6C!t0$!sw1Q88O4S8<!si&=!siF!#3[1?Q!v@%>O1S8?!ts%@!t1/!'0k8?Q!sL3S8AO4S8B!tY&C!uDH!sw0!'IX$8!&E|$8E!tQ@?Q!sG1O4S8F!tI&G!tII!s+2?Q7`!uB,H!t'0!s9$!&nj@!vx77!'5LCS8JO4S8K!u0&L!z%I!tC2?!tO1!#8`$!#8F'S8M!tF7N!s3,!v;3!sB/O4S8O!tl&P!ytI!s%56Q7!'6==!uX3!#:B-O4S8Q!tM&R!tM,7w!s:&S!ta67p!vR6!#7#0O4S8T!si$!zdL?Q!#7q%8U!u3=!ue$!sG1O4S8V!t9H!sl-!{j%!t6@!s//!w2-!#5L$O!tw$W!sk3!t\%X!t\K!#5$-!sr2S8YO!td'?Q!s3%O4S8Z!vsK!}34!s/06Q!#7p$!tC3[!s71!v^7?Q!sL3O4S8\!wHN!ti/!w286Q1!+a-7!s$/S8!sI$!v?'!sV%4S8^!wCT!s5+!s%'7~!t5/!|g-S8!#4o'!su-?Q!s=,O4S8a!tPN!ui'!t4,S8!}T-!xD38!}p2c!w<P!#?~2!|+:!sR%t!sR1!t@'d!|xS!s~3dO1S8e!t'6!s$$!ta=!vN/!s2$36O!vM$f!sb'S8g!sw44S8h!zXW!w^+!txP!}&4!'{2+S8i!sj44S8j!tk;8A!yE@!'a63!su%k!wd]!#397!u&5!s$6!y]@!wY51S8lO4S8m!w^Q?Q!v`5!sQ<!s823!,8A9!s$$4S8n!#95S!uM4!zw@!s]+f!tP81!tT%o!xz<l!w%?!s/,!s2$!#?s6!t61p!t6%5|!#u<&!s$;S8qO2S8rO2S8sO2S8tO2S8uO2S8vO2S8wO2S8xO2S8yO2S8zO2S8{O2S8|Q7rQ7sQ7qQ1YQ1HQ1`Q5hO2S8}Q8|Q1YQ8}!sC$!&~P%3RO2S8~!&}d$3RQ5mO2S90Q8|Q!s<+S!s<&1!s_&7cf9O2S92Q4gf9Q7fO2Q8|Q!s6%:!s6%7q!tH%!tC$!s/$7qQ5gQ1qQ8|!s/&7q!,8x%8|!s/%g035bS93Q7xQ8{Q93Q7|Q8zQ93Q86Q8y!s/$;Q8x!s/$=Q8w!s/$CQ8v!s/$GQ8u!s/$LQ8t!s/$PQ8s!s/$RQ8rQ4]Q8SQ8qQ3eQ4VQ7wO!&f7%!s$3pB012K!s+$Mf0O!&5E$L!s+$S!s6+M!s+$Nf4!s6&O!s+$Pf6!s6&Q!s+$Rp+033!s9&S!s+$T!'5`-012U!s+$Dp,2HTO5Q4^!tk%Q1M!s/$v!s/'{!s/&85!s/':!s/'<!s/'B!s/'F!s/'K!s/'O!s/'Q!sw'!t1'8T!s/'V!s/'X!s/'Z!s/'\!s/'^!s/'a!s/'c!s/'d!s/'h!s/'j!s/'k!s/'m!s/'n!s/'o!s/'pQ1QQ4VO1!w\9!s$CS94O3e!v^+g036<S95O3ef0O!&LA$7f0O!'[a&7j!#Xv,!#YV%!#XqFyQ7zf3Q7q!|y'!#3<&7vQ7{O3S9!#S\,7{!s:&7!s:,85!s:$!s7-:!s73<!s73B!s73F!s73K!s73O!s73Q!s727w!sH3T!s73V!s73X!s73Z!s73\!s73^!s73a!s73c!s73d!s73h!s73j!s73k!s73m!s73n!s73o!s73p!s7%!#7ED!s$5S98O2S99O2S9:!#7&/8}Q9:!#6w+8~Q90Q9:!s/$!#6P'j!#6P$;!#6P%kO2Q9:Q!s6%:!s6%!#6P'9:!#6P29:!#6P29:!s/'3Q96Q99Q4]Q97Q98!#5R&{!#5R$!#5@~!#5@J{Q!}o0{Q!}j$!&`4x!'V:[7jO2S9<!'W90!&r5E!&Yv$9<!',u,7!&^l$!&rM'!&sFC!tlFyO2!tiU!sa%z!'-k+!'9dM7jf0!#6<$0!#6<&!s?&y!#i=+!t&$!&bx1f8f5O2S9=!&[JA!#7W,n21110!s#$2!s/$!s'$!sF%i2h1!'fu$hp+02iO6Q1RfLO1g0385!#7\&p+02mfMg03:7!#nx1mfMf2f5O6f7!$E:$Ip!%+7&!%|k%:Q1SfMO1f0Q1Sf!+eR&@Q2=fO!#|/31HQ!,FN^O!,E91O!$6M%DfOO!,<=&O!,KA4!#yx&Z!#yx/N!#yx$[!#yx;Mp!'s2&!$T&+3NO2S9!%to+3JO2p+01Af|fxft!$Bo$f!$'X$p!$'E'p!$-,'p+03!%\;:!$C;%OOp+032Q4!s]$1Q2;fP!$507Q!v}8AQ2=fR!v7&!w+XR!w+2!ss'DfR!w++R!,OG<S!s3&!,Fl0!s<'DfS!sk+S!,Nh6p+01^!wo0R!'ve%!wo<Q!wt,!w_,RO2S9?Q9>p!'x+&!wj0p!$%w'p!$+p'!w|-!wh9!$H#%!wh%6!wh&5Q2;fT!$@+7U!wM_V!wM2V!v`+V!v`+V!,N{jW!t;&!,HR&W!t1+W!,Nq4p!'Uv$!wi-V!+#2'!wi:U!wn,!wi,VO2S9@Q9?!|w,!wn2p!$#i'p+03Bp!$/u'!x$%!wl9h!wn%!wl%:!wl&9Q2;fX!wl3!vJXY!w_2Z!w_+Z!vT+Z!,O/;[!sT+!,Iy+[!,O/2p+01f!w$0Z!w$%g!w$<Y!w,,!w$,ZO2S9AQ9@p!#4~0!w,0p+03Hp+03Gp!$%r0!w?%!w'9l!w,%!w'%>!w'&=Q2;f\!w'3!up']!up+^!up+^!,OH3_!sB+_!,OH0p+01j!v20^!v2%k!v2<]!v7,!v2,^O2Q9Ap!#3>0!v43p+03Lp+03Kp+03Jp+03I!vF-!v29!#8K%!v2%B!v2&AQ2;f`!v23Dfa!u^+b!u^'g03<2!+{V,;!s/%_mon!'>R%!,Ou\p+03_p!&I{&d!wt$O@!,Q#n!t'$O<f0!s{snO<!y2$Pp+01o!#;;/!,DR'!sA5!,=6/o!,5d4o!,-X>o!zM&c!s3$!+yJ5o!+sJ1o!+mb1oO!+h:,o!+h:6o!+h:620!+h:220!+sJ:!s$/!|0+20!|00d!|0$21!|0<!+iE%!#A>$!|0'dO2S9!$vT+3`!#@r$Wp!&u2&Op!&tj&!$<T&fzp+03Rp+03Qp+03Pp+03!{n$Np+03M!|@:!$<n%!|@%H!|@&GQ2;ff!|@3P!u?&!xl:22!xl<22!xl422!xl>22!xH-22!xl522!xl122!xl122!xl-22!xl622!xl83!xl43!xlI!sg+!u{=3!u{53!u{?3!uW/3!u{63!u{23!u{23!u{/3!u{73!u{84!u{44!u{E!{g,4!{g0h!{g%5!{g<g!{l,!{W,hO2S9CQ9Bp!+?H&!{b?p+03Vp+03Up+03Tp+03S!{t-!{`9!$ER%!{`%L!{`&KQ2;fj!{`85!xH=6!xH56!xH?6!w|/6!xH66!xH26!xH26!xH/6!xH76!xH87!xH47!xHG!se+!u^57!u^?7!u:/7!u^67!u^27!u^27!u^/7!u^77!u^88!u^48!u^C!z~,8!z~0l!z~%9!z~<k!{',!z~,lO2S9DQ9Cp!#8+'!{'Ap+03Zp+03Yp+03Xp+03W!{=-!{%9~!{'%!{%%P!{%&OQ2;fn!{%89!x-5:!x-?:!wb/:!x-6:!x-2:!x-2:!x-/:!x-7:!x-8;!x-4;!x-E!sc+!uI?;!t}/;!uI6;!uI2;!uI2;!uI/;!uI7;!uI8<!uI4<!uIA!zO,<!zO/40!zO%=!zO<o!zT,!zO+40O2S9EQ9Dp!#?Z0!zT?3^p+03]p+03\p+03[!zc-!zO8p!#?q&fv!zR%T!zR&SQ2;fr!zR8=!wt?>!wP/>!wt6>!wt2>!wt2>!wt/>!wt7>!wt8?!wt4?!wtC!u45?!th/?!u46?!u42?!u42?!u4/?!u47?!u48!,a[32!,a[?!z$,!$w#/44!z$%A!z$;23!z,,!z$,4O2S9FQ9Ep!#=s0!z,?3bp+03ap+03`p!#M>%!z<'!z$<!#Fx+!z'%X!z'&WQ2;fv!z'1!wb4A!w>/!,a652!,a612!,a612!,a6-2!,a662!,a672!,a632!,a6?!su,!,`K52!,`K12!,`K12!,`K-2!,`K62!,`K72!,`K32!,`K=!yU,!$tQ/4!$tQ$2E!yU<7p!yZ+!yU,8O2S9GQ9Fp!#<J0!yZ?3fp+03ep+03dp+03c!yi-!yU<!#Dp/!yX%\!yX&[Q2;fz!#4]2!u~$E!wL6!,`#12!,`#12!,`#-2!,`#62!,`#72!,`#32!,`#=!ss,!,_;12!,_;12!,_;-2!,_;62!,_;72!,_;32!,_;;!y%,!$tn/4!$tn$2I!y%<;p!y-+!y%,<O2S9HQ9!ws$o!y-I3jp+03ip+03hp+03g!y=-!y%<!#Bs2!y+%`!y+&_Q2;f~!y+8I!w92!,^e12!,^e-2!,^e62!,^e72K!w94!,^e;!sq,!,]|12!,]|-!sx%!tK3!,]|72!,]|32!,]|9!x\,!$tx/4!$tx$2M!x\<?p!xa+!x\,@O2S9IQ9Hp!#9X0!xa?3np+03mp+03lp+03k!xp-!x\<!#A$2!x\%d!x\&c!,2'4!x_-M!w&2!,]H-2!,]H62!,]H72!,]H32!,]H9!t9,!,\f-2!,\f62!,\f72!,\f32!,\f7!x;,P!x;0D!x;%Q!x;<Cp!x@+!x;,DO2Q9Ip!#8;0!x=?42p+041p+040p+03o!xL-!x8<!#?82!x8%h!x8&g!x8&G!x83!vm$Q!vm/!,\&62!,\&72!,\&32!,\&7g03=b!vo&Sp+04Gp!&4,$!vd:Fp!&5^&!#{%+4GO!$v6+4CO2S9Jp!&Qo&6p!&pe%!''z$jp!'Ph&bp!+o;%45p+044p+043!w$3!vq<Zp!'V4&Rp+01!$v]$3k!vq&j!vq&!$va,S9Kg03?R!$9X43TIDp!#r>N!'fU$1!+XW%LO!+X_+!-O[%!vf,p,1L!$%{-S!to%!ve0!vK~!vK:!#41/1Jf_fsf[g03AB!s6%lO2fmQ48Q4UQ1Up+04FO1!s3$Tp+01Kf0O2i2i1spB012ig03C;Q7[!#4~$!w=$!$tW:!sF&fnfqO8!t&-10Q7!$tV&88!$/A+89!#3c&!$to;?Q!$e$59L!sj,1[Q9LQ1\Q2TO1S9MO2S9NO2O2S9OO2!tF0!$0H'!tF09L!s?,!s`%Q!$rN,88!$@V+!s]&!$@VF88Q89!$@V:8:O3S9!$dC,7{!s:&Q!$;v,5!s:&!$cD,8:!s:&!$cD,8<!s:$!s7-B!s73F!s73K!s73O!s73Q!s727w!sH3T!s73V!s73X!s73Z!s73\!s73^!s73a!s73c!s73d!s73h!s73j!s73k!s73m!s73n!s73o!s73p!s7%!$@\RS9TO2S9UO2S9VO2S9WO2S9X!$@b3X!$P[44OO2S9Y!$PE$4O!$PE%ZQ9XQ!s<+P!s<&[!s_&88!$A1$\!$A1$89O2!sV$!s6$:!s6%!$A1+X!$A13X!$A13X!$A1,PQ9W!s/$QQ9V!s/$RQ9UQ4]Q9SQ9T!$AC%8:!$Oo+pB!$AGo40!$AGT8:!$AG/8:Q!$L3<9L!~[,!~y'!~[GIQ8J!~[<KO3S9]!s:-{!s:&^!yu-5!s:&_!s:-:!s:&`!s:-<!s:&a!s:-B!s:&b!s:-F!s:&c!s:-K!s:&d!s:-O!s:$!s7-Q!s727w!sH3T!s73V!s73X!s73Z!s73\!s73^!s73a!s73c!s73d!s73h!s73j!s73k!s73m!s73n!s73o!s73p!s7%!~gKS9eO2S9fO2S9gO2S9hO2S9iO2S9jO2S9kO2S9lO2S9m!~s4m!~s,9YQ9ZQ9m!s/$!~L'9L!~L%n!~L%9NO2!sI$!s6$:!s6%!~L,m!~L4m!~L4m!~L-]Q9l!s/$^Q9k!s/$_Q9j!s/$`Q9i!s/$aQ9h!s/$bQ9g!s/$cQ9f!~p$dQ9e!~p'K!$[a4!~x~!~xLK!~x1K!$MA~!$MA[9LO2S9o!$MAZo!sm'M!$M<r8I!$M<[8J!$M<Q9O!#B}&I!#C\,!+MX,!$L~$Q!$LvB!sl,3!sl%3!sl&e!$M8ID!s+$hp+03dO7!#Fq$2TO1g03E1!#JB$+04Fp!&k7$O6g03Fe!#GK$WO2fVp!-HM%HTg03H`!#Jc$!$-b/!s40Q!s1%!s:-O2fQ!+/5d!xc96R!+/OPa!+/O,!+/''!+/,PHQ6SQ!+/3+f1!+/2%6U!xJ&!+-{'Q!+-fC7fIfEf1Org03JE!,@M$2SQ1!#O#-+02SO3Q9KO4eO7i2j3_H!%K`$ji2k4RG0!%u%$k!tX%n2!xj%01012!y%&!xv%i2l3_H!#4u$l!sSEm3_H!t$%m!sSEn3_H!'wY$n!sSEo3_H!s3%o!sSEp7RGimsh!tY%p!sW'1!sW<q6RGimg!sV%q!sVEr2_H!s2$r!t[Es6RGstk!t&%s!sV?2!sV$t4RG2'!s4$ti2u3GU!wE%ui2v3SE!s3%v!sn+0!tF;w3AS!sS%w!sSEx3FR!sS%x!sSC!wK2!sL?r!sL?!ud%y3BA!+B|$yi2z4ATX!s4%zi2{5HEAP!s5%{i2|4HPR!s4%|i2}2ND!s2$}Q6_f0O6!sw'~4HS!s[&~!sS&303ST!s9$3!tl%{!s+$~!u:H|!x|CpB0130!xvD313MI!w%$31!sSCf|f!,ca&D!tM20!t#522m!s~%2!sR%i331x!t'+!sW$133!sW-42w!t'$34!tW2!sR652w5!sR$5!sRE62w4!sR$6!sRE72w!u'%7!sRE82d7!sR$8!sRE92d!uR%9!sRE:2d!uR%:!sRE;2d!uR%;!sRE<2d!uR%<!sRE=2d!~x$3=!sRE>2d1!sR$>!sRE?3rb!s3$3?!sSE@2w!tS%@!sREA2w!tS%A!sREB2w!tR%B!sREC3LE!tS%C!sS7!s/%i3D2PO!sL$Di3E4SO!#5f$3E!sZ=!t/%!s+$fi3F4RNG!t6%Fi3G2s!s2%Gi3H1un0113H01010!#:7$hQ1!+D3-!+D?CiO!+>XH!+>Kp!+=z=!+Ca,!uG$!v+%!#>I$5!,OK$!&Kb$!&0i$tQ!+D'3gO3!+D$C!s+$heO;O5ODi3I3sfEpB213IOD!%\<%ri3J3RG!x}%J!wt2!#6+5K3RRB!sS$K!sSEL3RRF!sS$L!sSEM3RRS!sS$M!sSEN4RGfs!sT$N!sTEO6!#?^$!sV$O!sV'!#?,;3P5RGimg!sU$P!sUEQ5RGtop!sU$Q!t\ER5RGstk!sU$R!sU?2!sU$S3GU!~8%Si3T3SE!s3%T!s`+!#>{:3U3AS!sS%U!sSEV3FR!sS%V!sSEW3MI!sS%W!sSEX3ST!sS%X!sS?!#M7$!{P$d!-q/2cO!,yn/fg!,XX&O5fe!#se'f`!~$+!/-T$!#sN$ff!#sX&fbO2!/?g:fPf!&Qm:!/G:%OOfJQ29fIQ2;fH!#v^-ei3Y2G!#:R$Yi3Z2G!#:2$Z!v;E[2G!#6$$[!sRE\2!#5x%\!y{E]2G!w:%]!yxE^2RK!sR$^i3_2RG!s2$_i3`3SO!}u%`i3a2B!tK%ai3b4ATXR!s4$bi3c3HP!t:%ci3d2C!s?%di3e2mm!s2$ei3f2fc!s2$fi3g1!s|%!|o$2W!s+$X!s+$Y!s+$Zi3h3x2!v6%hi3i3x2!tJ%ii3j3x2!t<%ji3k3x!#69$3ki3l3x19!s3$li3m3x18!s3$!tQ$2!,lD$\!s+$]!s+$^!s+$_!s+$`!s+$!$yq$!-&?$!t{$2d!s+$ei3n2!,S3$3ni3o3ca!~K%oi3p1A!s1$pi3q4buf!s?%qi3r3RN!vh%r!sk$ii3s4code!s:$so").
Qed.

  (* [comment removed for export] *)
  Lemma phaseDE : forall bufp A cap DATA cw Lc cfg sc s RNG ms,
    RUN0' bufp A cap DATA cw Lc cfg sc s RNG ms ->
    implMAC RNG (main_tail bufp cw cfg (skipn (Z.to_nat (6 + Lc)) (map bv_unsigned DATA))) s RQEXIT ms.
  Proof.
    intros bufp A cap DATA cw Lc cfg sc s RNG ms R0.
    destruct R0 as (x1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & x23 & F & fc & mm & junk
                    & -> & HD & BU & BA & ARG & RG & FRM).
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    pose proof BA as (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & [errv ERR] & SOF). unfold AMFRAME in FR.
    pose proof BU as (P0h & SO0 & RK & HA & BLK & [CAPR CAPK] & LENR & BR & RGA & RGAS). unfold MAX_INPUT in CAPR.
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & RG0 & _).
    destruct HD as (LEN6 & LENC & CAPM & _ & CW & EL & LR & LCW & ECW & ECFG & CFGR & SCR & TB). unfold MAX_INPUT in CAPM.
    pose proof BLK as BLKB. apply (proj1 (rw_cells_app _ _ _ [CB (length DATA) DATA] _)) in BLKB. destruct BLKB as [BLKB _].
    apply rw_cells_bytes_at in BLKB. cbn [cells_bytes cbytes app] in BLKB. rewrite app_nil_r in BLKB.
    destruct (drv_got_of_aheap AI _ _ _ _ _ P0h) as (_ & _ & _ & GSSP).
    unfold main_tail. rewrite ECFG.
    (* [comment removed for export] *)
    apply implMAC_from_evtF. zstep. zstep. zstep. zstep. zstep. apply evtF_done.
    eapply implMAC_bind.
    { eapply (TRUN L RNG RSTK) with (lo := LO) (p := bufp) (cap := cap) (LB := [HB bufp A cap]) (canary := canary);
        rewrite ?(unsigned_lit (usp + -128)) by lia;
        first [ exact P0h | left; reflexivity | exact TR | exact HI | exact ST | exact BOT | exact MI | exact FRM | exact RCS | exact ROD | exact RCB
              | exact HUL | exact UM_14c | exact UF_1a0 | exact UM0 | exact UF0 | exact RGtop | exact RGimg | exact RGimsh | exact RGfs
              | exact RRS | exact RRF | exact RRB | reflexivity | idtac ].
      all: try (unfold zlength; rewrite ?length_map; unfold ATARGET_RUN_STACK, AHARNESS_STACK; lia).
      all: first [ intros b [<-|[]]; do 3 eexists; reflexivity
                 | rewrite zbytes_map_unsigned'; exact BLKB
                 | apply map_unsigned_range
                 | rewrite SO0; exact SOF
                 | split; [exact GSSP| exact GU]
                 | clear -G5; Z.div_mod_to_equations; lia
                 | unfold zlength; rewrite length_map; f_equal; lia
                 | eapply rng_sub'; [exact RGstk| lia]
                 | exact RK
                 | atop_facts; lia ]. }
    cbv beta. intros r s1 RNG1 ms1 [LE1 PO].
    destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & m1
                    & -> & RR & MI1 & FRM1 & ST1 & DP & HP1 & SOF1 & SSP1 & RK1 & ATXR1).
    rewrite ?(unsigned_lit (usp + -128)) in ST1, DP by lia.
    fix_ret.
    assert (BA2 : ABASE2 m1).
    { eapply (ABASE2_after_adrv [HB bufp A cap]); [exact DP| exact ST1| exact MI1| unfold AMFRAME; exact FR| exact AS| exact SE| exact GU]. }
    assert (RG1' : RNGS' RNG1) by (eapply (RNGS_mono rng_fs rng_fs_mono); [exact LE1| exact RG]).
    clear DP.
    rewrite main_tail2_fold. apply implMAC_liftA. unfold main_tail2.      (* [comment removed for export] *)
    rewrite TB.
    destruct (Z.lt_ge_cases sc 0) as [SNEG|SPOS].
    - (* [comment removed for export] *)
      replace (sc <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (Z_to_bv 64 sc) with (Z_to_bv 64 (sc + 2^64)) by (apply Z_to_bv_eqm; rewrite <- (Z.mod_add sc 1) by lia; f_equal; lia).
      apply implMA_from_evtF. zstep. if_cases K; zify_cond K; [| exfalso; rewrite ?unsigned_lit in K by lia; lia].
      zstep. apply evtF_done.
      apply implMA_bind_assoc. eapply implMA_bind; [apply atarget_alloc_count_spec|].
      cbv beta. intros n s2 RNG2 ms2 (-> & -> & -> & ->). apply implMA_retb.
      fix_ret.
      unfold COUNT_MAX. change (if 0 <? 251 then 0 else 251) with 0.
      apply implMA_from_evtF. zstep. zstep. zstep. if_cases K2; zify_cond K2; [| exfalso; rewrite ?unsigned_lit in K2 by lia; lia].
      apply evtF_done.
      eapply free_return; [unfold COUNT_MAX; lia| exact HP1| exact ATXR1| exact BA2| exact SOF1| exact RG1'| exact RK1].
    - (* [comment removed for export] *)
      replace (sc <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      apply implMA_retb.
      apply implMA_from_evtF. zstep. if_cases K; zify_cond K; [exfalso; rewrite ?unsigned_lit in K by lia; lia|].
      zstep. zstep. apply evtF_done.
      eapply free_return; [unfold COUNT_MAX; lia| exact HP1| exact ATXR1| exact BA2| exact SOF1| exact RG1'| exact RK1].
  Qed.
End D.
End CANSEC1.
