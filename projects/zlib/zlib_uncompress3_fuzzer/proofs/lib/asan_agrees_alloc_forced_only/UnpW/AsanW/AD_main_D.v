(* reloc-zl14c 125f9543b1420f5f197248666ec8bc31 *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX Bytes InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree Keeps FmtFp F_fmt_fp_lib Printf_fmts Printf_pieces.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim STree Monad Stdio Driver Adapter Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import CTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import CMonad CMonadX ProgAC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require AdapterC DriverC HarnessC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg ABase RtCells AProto AMalloc_iface AUri_kit AHarness_iface F_syscalls StdioFiles Stdio_kit Stdio_kit2 Stdio_iface F_printf_iface MonadF Strnlen_iface I_printf_formats I_read I_memcpy ADriver_iface AD_kit AD_ctx AD_diag AD_main_A AD_main_B1 AD_main_B2 AD_main_B3 AD_main_B4 AD_main_C.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import CProto CProtoX.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AD_main_D () := KReplay.lz_vm "#$oyI47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4Spec<AsanProgDeps3APS00C!t8uLibA5ExecF9footprintC!uGy8AsanCtrl4aptrI45stdpp9bitvector;definitions2bv00K!w==N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!yF,4Init9Datatypes6option00!sH25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!v0>Z01!w~z6Driver9COUNT_MAXC:!t6tUnpW5AsanW=AM!sE%iface5AHEAPC!|p~!|p'5aps_mK!x$;4list02I!uq~W5ABase6ablock00K!t:~!t:21!t:~!t:-kind01!w&B1!yu~nW9AF_atexit:atx_cellsRC<!t@~9AD_main_D7CANSEC11D6ABASE2!u`~nW:StdioFiles;stdout_file!|Z~!|Z+6aps_so!x7~!vu-A4RNGS!t:~nW8AUri_kit!uO$ok!vbu3Lib8RunConst4ATOP!uG~nW6AD_ctx3ALO!#:$72eq!#:#=3add!#:$?2!#@7y6Shadow5KHIGH!tm=pow!sC<6modulo!yE~!yE/implMA!}%z5Monad5mbind!#?X;4unit!#Dhw!~T47afree_M!ue~ad4mret!#3_~!#3_+C6RQEXIT!~Ly6MState2MS!t-y5Frame3mkRC!#H8?7Z_to_bv!~/@3C!#>^~!#>^$3ATPK!#G_B!#3`u6Common8PropExec7seg_rom!ui~nW4AImg5asegs!xm~e3st!#:Ky3Mem7mem_inv!#:I~!#:I&7AMFRAME!t:~!t:+5ASTAT!t8~nW;Stdio!#LR$=stderr_wfile0!wuy4Step8rw!#Fo$!#EN~W:F_syscalls9ssp_guardI!{KyCells4cell00K!t1~!t1%1!#Yv~F3rng!#@b<sub!#7&~!#7&%6al_top!#<N~W9!{a%kit4rrng!#VK~W=A!#Wb$!|w%4RFMT!uR~!uR/8RB!#N3$!#4_~W6MonadF4rng!#Ciz6Prelim7zlengthC!#=8'5Lists7ListDef3map!#?O@;bv_unsigned!sl<nthI!#Uu@0!#>b;3nat01!#Ip<of_natC!#?I;!uW%!t,A2!#JW~!#JW+@!#JW$_from_evtF!#4$zStepF<sf!t3$_stepI!#d;9?!s<2>Riscv!sE+=machine_state00K!#f]C1!yEAD!#En%_obligation_1K!#f$?5Instr5instr08!sRHaluop0!s~B!#g$&4tree02!sSO1!#FPC!sH3!#T/+1C!wQY:fetch_wor!#O}=bool!|Z>!sF%2!tPZ8is_ecall!tN=prod00I!x>M!tz>!sr$1!#l4ADecodeC:d!s-$_any!#Zdy!|a$ast8sf_congTK!vcY>!|`'result!uWC3Sem5alu64!#o5H4sex!#5c2!z:%8eq_trans!#N&~!#N&$8alu_addi!#Ft}D!#9k&_!#3X&add!uo87f_equal!#99;7add_0_r!}i84True01!vq<ind_r!#5J@6!tk&!#Vo~;lit_add_lit!#6MM3!|<~Fast:sf!z3%MR!}N~!}N/1!t6~Fast7sf_btgt!#JS~F9evtF_done!#@#~!#@#+;!#@#%bind!$%-y5Stdio9!#nq%st00!uQ~!uQ-8aps_rest!#KX~!#KX1:dfree_po!tD~!tD57!tD%M!#?`8or01C4!#5X%!#Hm$4List2In!#4G~e<!#7N'lit!#9q{7RunDraw:atop_range!#8=;>pow_pos_nonne!#TK<2ltI!#8`<!#pV<:pow!t&'!w7'9micromega9SatDivModCZ_mod!sP&!s,&I!sW5:ZM!s1';!t8%!vW$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@!sbA2I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!t<<4!$%W&!t\D5!sJF4K!u$L!tA77EnvRing5PExpr!sI8!st13Op2!wk8!sp22!#I@<unit!uvH!t5F!sIF7!uJI5!x><8B!t_&!sH6!{K-CZ!sT$Checker_sound!#N9A1!sxA=!sx0!sR6!{C&4find!#ao~!#ao%;AFREE_STACK!vsI!z1F4!#Gr73not!uH~!uH'8!uH%PC!zLF7!#8M75Fals!#8N>7div_mod!#ft<mu!#KS<3div!sC<=mod_pos_bound!sMAneg!sM25!u\$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!#>iw9LiaTuning9zify_doneK!|7@!#9V/3!zYD!#:S%4!z[>3Pol!z|G5!#Io~F7rng_sub!t3z6ITreeA5fp_le!$2A9x00!#D?~e6ret_pc!#G?~!$D\1:aheap_pres!tD~!tD33aci!#5#~!#5#%9lb_remov!#P9z3U3A=AHarnessIface@astk_shadow!vt%!y`76!#Xk$!sB<sym!#X`~e;!y~%_even!xe~!xe39AI_hb_ids!#E0'!#N+,5NoDup!#RZ~!#xC+!tT%!#Sl~!#Sl+?!zD+_headA!#w5~!$H{,@!$H{+!s_%!#w=~W6AD_kit4dcli!t7~!t7+?m!sR$_of_d!#VJ~!vs28atx_addrI!#VG:0!ut~!ut%ctx6ci_drv!#fQ8and_i!#H<3!tp,2!#Yn~!#Yn1>drv_img!#Vu$s!$PD~!$PD7A!$PD$_after_adrv!tQ~!tQ9:!z^$!tJ%:!tJ~!tJ+A9RNGS_mon!$I&~!$I&,:!#dP%!$E=~!{c-<a!u]$return!~V~!~V/Batx_exit_of!$XP&!#5<~!#5<%B!$W+,_m!#7l~!#7l$!xA+>!$W5$_of!#gF~!#gF$!$=o-B!$=o/!$Ytz!#Jr+8!#Jr%'!t4~cF4evtF".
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
  Hypothesis UM_e48 : In [AMALLOC_PC; 0x8c6c8] (al_U L).
  Hypothesis UM_e9c : In [AMALLOC_PC; 0x8c71c] (al_U L).
  Hypothesis UF_ec0 : In [AFREE_PC; 0x8c740] (al_U L).
  Hypothesis UF_ff0 : In [AFREE_PC; 0x8c870] (al_U L).
  Hypothesis UM_14c : In [AMALLOC_PC; 0x8c9a8] (al_U L).
  Hypothesis UF_1a0 : In [AFREE_PC; 0x8ca3c] (al_U L).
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
                 first [ tryr2 0x65ba90 0x65ba98 | tryr2 0x67bda8 0x67bdb0 | tryr2 0x67bdc8 0x67bdd8 
                       | tryr2 0x16a820 0x16a821 | tryr2 0xd5310 0xd5311 | tryr2 0xd1eb8 0xd1ec0
                       | tryr2 0x67c228 0x67c680 | tryr2 0xd4a68 0xd4a70 | tryr2 0xd4980 0xd4a10 | tryr2 0xd4978 0xd4980 | tryr2 0xd4888 0xd4890
                       | tryr2 0xd6190 0xd6194 | tryr2 0xd4aa0 0xd52e8 | tryr2 0xd6230 0xd6238 ].
             - unfold astat_sh in Ha. split; [| rewrite ?shad_div in Ha; unfold ASHOFF in Ha; not_ivs]. destruct Ha as [Ha|[Ha|[Ha|[Ha|[Ha|[Ha|Ha]]]]]].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x22760 0x22780); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x22840 0x25300); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x22da0 0x246a0); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x246e0 0x24860); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x25340 0x25400); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x60b000 0x65b000); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0xd4aa0 0xd52e8); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity]. }
    split. { destruct SE as (flags & mode & e & wend & tail & Hc & HR). exists flags, mode, e, wend, tail. split; [| exact HR].
             eapply rw_cells_magree; [exact AG| exact Hc|]. intros a Ha. cbn in Ha.
             split; [apply (ci_drv AI usp DRV_CI LB RSTDERR (RSTDERR + 232)); [unfold drv_img_ranges; cbn; tauto| lia] | not_ivs]. }
    eapply rw_cells_magree; [exact AG| exact GU|]. intros a Ha. unfold ssp_guard in Ha. cbn in Ha.
    split; [apply (ci_drv AI usp DRV_CI LB 0x67bb78 0x67bb80); [unfold drv_img_ranges; cbn; tauto| unfold ssp_guard; lia] | not_ivs].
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
      (GST8 0x8c868 x1 t0 t1 t2 (Z_to_bv 64 code) (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm).
  Proof.
    ltac2:(KReplay.run1z (kr_t_AD_main_D ()) [] "#/ccp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000NS11g0028S12g003_S13Q10Q!sD$5DS14g005gS15g006ES16Q!s%1g006jS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>Q!s%ag007OQ!tY$8;S1?!tP$!tH&@O1S1AQ1>O2Q14Q15Q!tL%BO1S1C!sc%8`S1D!sD'!tt$EO1S1FO1pB1!v2$Gg009BS1Hg009]S1Ig00:9S1JfNO2Q1IfNg00:WO2O2g00<?S1Kp,2rcp,2AIp,1LfMg00>0S1LfNO1g00?ZS1Mg00@:S1Ng00AfS1Og00CRS1PfLO1fKfJO3g00E>S1QQ1NO1O3f1O7g00E^S1Rf2!so$GPS1Sf3!s2$IHS1Tf4g00K<S1UfQO1!t_$LgS1Vp,6rng_fsp,3uspp,4RSTKp,1Lp,4argvp,2P0p,2P1p,6slack0!s/'1p,3RA0!s+$1fQO<g00NS!uY&1LfSO3p,5geoA'Q1HQ!v>$P@S1W!sI$!tj$QdS1X!tI%O1O2S1YQ!vm$SLS1Z!yn%SfS1[Q!sL,g00TCS1\Q!yt4!s%-?!s54?!s;'!s/%!xp$]O1S1^O1!s$GS1_O2!tR&3S1`!uH+TaQ!u91a!sA%Q1[!s<%Q!tz0?!zC+bO1S1cO1S1dO1S1eO2S1fg00VES1g!s['!sR&h!s6$?Q1^O1S1iO1S1jO2S1kO2S1lQ!vJ'VbS1m!tD-!|f$nO2S1oQ1JO3S1pO2S1qO2S1rO2S1sO2!t|$YQ1sg00WBS1tQ10fUg00XoS1uQ!~P$ZRS1v!t1%[2S1wfTO1Q1vg00\^S1xQ11Q10fXO3pB0000O5fVg00^@S1yg00_nS1zg00aNS1{fQg00bnS1|Q1=!vB+g00cTS1}!uj$!~b$~O1S20O2S21O2S22Q!sW&!xfA!w&+:O1S23!x=<2S24!sx%g00d2O2S25fPfOfN!s<%fWO2S26!s3&SO2fMfLfKfJfIfHfGfFfEfDfCfBfAf@p,2S8p,2S9p,3S10!s+$1f?f>f=f<OOf;!u37!zL/6!s>4!sA+9O1S27!u;7S28!s,%9!uM/:f:g00eYS2;Q1>O1S2<f9g00f;S2=g00geS2>O1O7O6f0!xg%!xp$`Q1rQ!xk%YQ!xf$Q!xa$Q1wfX!x\$Q!xW+\!xW-ZQ1yQ1zQ1{fUQ22Q24Q25fTfSfR!v\&[O2S2?Q26fQ!w%%!vj7!vb:!w$&OOf?Q2:f>Q2<f=Q2=Q!u:/!u1%HQ1aQ1q!u:&]!u:3\!u:2`!u:-^!u:,Y!u:,XfWfV!u:&_O2S2@Q2?fU!uR%!uB7!u::!uX&OOfCQ2:fBQ2<fA!u:3!u1%HQ1lQ1p!u:&a!u:3`!u:2d!u:-b!u:,]!u:,\f[fZ!u:&cO2Q2@fY!uO%!u?7!u7:!uU&OOfGQ2:fFQ2<fE!u73lQ1pfDQ1SfHO1!#7k$iMS2AQ2>fI!#5x,Q21O4!sF%jmS2B!sF$O2!s8%lOS2C!#:$&2S0p,2S1p,2S2p,2S3p,2S4p,2S5p,2S6p,2S7p,2J8fIO;!sh%n;S2Dp,3TID!s},oeS2EfIO1g011\S2F!tC$g013@S2GQ1Mg0152S2Hg016Up,6canaryO1Q1QQ2HO1O3S2IO4O2!s$%!wf&f!wf3e!wf2i!wf-g!wf,b!wf,af`f_!wf&hO2S2J!s3&dO2f^f]!x/%!wz5!wp:!x8&OOfLQ2:fKQ2<fJ!wp2!wY%K!wY6Q!wT%L!#8b$!wOYL!wO$Q!wJ+!ss'EfLO1Q!w@%LQ2GQ!vn1!tJ'M!tJ_M!tJ2!ss'EfM!tJ+M!tJ1!x8&j!x83i!x82m!x8-k!x8,f!x8,efdfc!x'&lO2S2KQ2Jfb!xP%!x97p!x19!xO&OOfPQ2:fOQ2<fN!x13!vJ$OO2S2L!vM]P!vM2P!vM+P!vM+P!vM3!t;[Q!t;2Q!t;+Q!t;+Q!t;/!w`&n!w`3m!w`2q!w`-o!w`,j!w`,ifhfg!w`&pO2S2MQ2Kff!wx%!wh7p!w`9!w~&OOfTQ2:fSQ2<fR!w`3!v;XSO;S2N!v>0T!v>+T!v>+T!v>1!sT-U!sT+U!sT+U!sT,!vj&r!vj3q!vj2u!vj-s!vj,n!vj,mflfk!vj&tO2S2OQ2Mfj!w&%!vr7!vj:!w0&OOfXQ2:fWQ2<fV!vj3!uT'WO2S2P!uW&X!uW+X!uW/!sB$Y!sB+Y!sB'!uq&v!uq3u!uq2y!uq-w!uq,r!uq,qfpfo!uq&xO2Q2Ofn!v-%!uv7!un:!v4&OOf\Q2:f[Q2<fZ!un3Ef[!u?+\!u?'fWQ!#NlnyO<Q1Hg0188S2Qfz!#Mw/19YS2RQ1f!#LH02SO3!w0$!sV1Q2Rg01:6p,1LO1!sY2T!sY/!#I2@~!#FU&U!s,%VO1S2W!s;'XO1S2Y!#IvH!s%%!#O[4cO1S2ZO1S2[O1!s$ES2\!u4M!tH2!tN/!s%G!#ON$2]!s,%!#QJ7S2_O1S2`!sB7!sN1a!t{-!uy+!tr5!sA-!v4%b!t#Cc!v-$!zD-1Lfz!}5$g01;`S2dfz!zS&!}K&dfzg01=LS2e!s80?<S2f!s`'@lS2gfzO1!w3'!{,$Q1[Q1[g01BUS2hQ10g01D;S2iQ1F!s4&WS2jQ1EO1S2kg01EAS2lg01E]S2mQ1FO1S2ng01F=S2o!|0&Q1Q!s@&pO4!#3B$\!wE%2Q2hQ1F!|G+O2O2S2q!xq&!uP$3RA0O2Q1IQ1hg01F\g01G<Q2n!t'&O2!{\%r!u?&{!}A$!u?%!t+$0Q!u5'Q2kQ2lQ!tn$G\S2sQ2oO1!ts'!tkC1!tk%tO3Q2df{!~3%O2O2!#]2$!#B7&!s$/!#5`%{!#5`2z!#5`1~!#5`,|!#5`+w!#5`+vfuft!#5`%}O2S2u!s3&yO2fsfr!#6%$!#5t4!#5j9!#62%OOfaQ2:f`Q2<f_!#5j2Qf|!#3y/!#49+}!s>0!#3v+}Q2YQ!}x-}Q2aQ!{$8}!zX+}!z{3}Q!zv-}Q!zq&Q2gf}!zl+}!zl%!y@-}!y@+!xx+~!xx%!wx'~!wxI!sa%!uW:~!uW2~!uW<~!u9+~!uW3~!uW/~!uW/~!uW+~!uW4~!uW4p+01@!uZ0!s8&!u]C!zU%!sS$!zX3~!zX1p+01C!z[,p+01A!z^,{!z^,zfyfx!zQ%p+01BO2S2vQ2ufw!zy%!zb7!zZ:!zx&OOfeQ2:fdQ2<fc!zZ4!tY&!wl7!tO$!wo1!s9&!wr9!u#&!w-%!s3$!wx2!sd&e!s62!w~+!sg%1!t9-!x+3!s;&!x/6C!x/4C!x/G!se+!u^5C!u^?C!u:/C!u^6C!u^2C!u^2C!u^/C!u^7C!u^8D!u^4D!u^C!ze,D!ze2!tW+!zh1G!zh1E!zh+p!{Q$!zk+~f}f|!zk,FO2S2wQ2vf{!{-%!zs7!zk:!{1&OOfiQ2:fhQ2<fg!zk8E!wp5F!wp?F!wL/F!wp6F!wp2F!wp2F!wp/F!wp7F!wp8G!wp4G!wpE!sc+!uI?G!t}/G!uI6G!uI2G!uI2G!uI/G!uI7G!uI8H!uI4H!uIA!z9,H!z96G!z95K!z91I!z90D!z9+p!|-$!~k$!#4n$!zB'JO2S2xQ2!t-$@!z`%!zM7!zE:!zc&OOfmQ2:flQ2<fk!zE8I!wg?J!wC/J!wg6J!wg2J!wg2J!wg/J!wg7J!wg8K!wg4K!wgC!u45!tx0K!u46K!u42K!u42K!u4/K!u47K!u48L!u44L!u4?!ys,L!ys6K!ys5O!ys1M!ys0H!ys0Gp!~6$!#5T$!ys'NO2S2yQ2xp+01Dp!zB1p!z/9!z#:!zE&OOfqQ2:fpQ2<fo!z#1!w^4M!w:/N!w^6N!w^2N!w^2N!w^/N!w^7N!w^8O!w^4O!w^AH!sM,!ts4O!ts2O!ts2O!ts/O!ts7O!ts8P!ts4P!ts=!yQ,P!yQ6O!yQ5S!yQ1Q!yQ0L!yQ0Kp!}U$!#4l$!yQ'RO2S2zQ2yp+01Hp!yx1p!yeE!y]:!y{&OOfuQ2:ftQ2<fs!#4^2!v'$Q!wQ6R!wQ2R!wQ2R!wQ/R!wQ7R!wQ8S!wQ4S!wQ?!ss'S!t]2S!t]2S!t]/S!t]7S!t]8T!t]4T!t];!y-,T!y-6S!y-5W!y-1U!y-0P!y-0Op!|o$!#4#$!y-'VO2S2{Q2zp+0!#6|%p!yU+p!yBQ!y::!yX&OOfyQ2:fxQ2<fw!y:8U!wG2V!wG2V!wG/V!wG7V!wG8W!wG4W!wG=!sq'W!tK2W!tK/W!tK7W!tK8X!tK4X!tK9!xj,X!xj6W!xj5[!xj1Y!xj0T!xj0Sp!|;$!#3@$!xj'ZO2S2|Q2!yB%p!y91p!x~U!xm8p!y<3OOf}Q2:f|Q2<f{!xv8Y!wA2Z!wA/Z!wA7Z!wA8[!wA4[!wA;!t9'[!t9/[!t97[!t98\!t94\!t97!xR,\!xR6[!xR5_!xR1]!xR0X!xR0Wp!{g$!~d%!xR'^O2S2}Q2|p+01Tp!xy1p!xfU!xR<!x|3O!sz$BQ2:p+01AQ2<p!#N{$!x^1!w;$]!w;/^!w;7^!w;8_!w;4_!w;7g01H;!vn'!w=6^!w=5b!w=1`!w=0[!w=0Zp+01Yp!}m%!w='aO2S2~!s6,]O2S3!#7W$p!wl+p!wYZ!wJ<!}W3OOS3!s?$E!wM&D!wM&C!wM,g01J2S32Q2>p+01_g01K\S33!zh,`!vQ6_!vQ5c!vQ'S34!vT%aQ1yf0O6i203ms'pB0120Q!t`Bg01LcS35Q1B!$<f&?!#m20!#m>1!#k_18O1S36O1S37O1S3!s5$!$7K+1S3:!#ka33;g01MFS3<Q1BQ3;O2O3S3=g01N9g01NeS3>Q35Q1A!#m2&@O1S3?O1Q3<!s<&!s}$2O3!sN,!tS%@!sI&3@!sD+5!#p[$3AQ1JQ3<Q!s/$!tB%BO4S3C!t4$!u/$DQ1zg01OQS3EQ1>Q!s+@g01P>!$9n$3Fg01PkS3GQ1!xE$FO2Q3FO4Q!s8+RO2S3H!s;2XO2S3I!s{'F!s?,J!sf&S3J!sV'Q24O2S3K!tW1!sZ-N!sZ+L!s;,VO2S3M!sT3!{$$!sU+NO4!tc/[O2S3O!ul7!t;-P!sd+P!tm&30O2S3Q!t942S9!sR+R!t6/ZO2S3S!t0<L!s\+T!s;,TO2S3U!sT6H!sT+VO4S3W!uI$2<!x0=!sb-Q!sb+X!w1'~O2!u?68!sO+Y!w\,5O2S3Z!t'<M!xx4U!t&5+01I!sN&O4S3[!t+,2O2S3\!u7BO!tf+]Q!wH63S10!sH+^!tY/YO2S3_!s~<K!s\+`!s;,SO2S3a!sT6G!sT+bO4!s$%p!#SV+!#x5/!$CM+S3cO2S3dp!#6+;QMS3eQ1DQ1CO1S3f!t?$CQ3=O2S3gO2Q1ZQ3fg01QgS3hQ2>Q2:O2Q3gO3dQ3eg01RiS3ig01SIS3jO2S3k!sZ$!s9$iS3lQ3=O1Q3j!sW%Q1Dg01TiS3mg01UIS3nQ1!{B$oO1S3pQ3GQ3og01V5S3qQ!sD$Q3CQ3DO!}W$r!ta&pg01VUS3s!t,&rO3dg01WFS3tQ!$Td%1XnS3uQ33Q1z!zi=!s+%bQ3a!y`&_Q3`O4Q!~j,]!wL,WO2S3vQ!~3%S3w!s@,\O2S3x!s{1!{W+}O2S3yQ!}X%OQ3[O4S3zO4S3{!|UC!#5'$S3|!sr&!#<s'bO2S3}O2Q!|=%!|2+LQ3MQ3JO4S3~O4S40Q!{H3!#3Z%f0O2S41Q!zs%SQ!~5%!ym%FQ!yK%E!yK&D!#@x,2i211tpB0121g01Z6Q3>Q30g01Z^S42Q3AQ1=Q3BO3O3S43!sA%[IS44Q1>Q43!zp'[p!#D1$JO2S45O2S46Q30Q!sM4Q2j!sw$0O2!#9Q$2Q46g01[gQ30Q3A!t9$g01]R!sw,O6g01_BQ10!vR+O1Q4!#EL$g01__!s0$O1O6O6O5g01`@S47g01`\S48!s[+Q1[Q3cQ3D!#Fm$>Q1Z!vX$!}+4!}2+8!#<{/49O2S4:O3i221b!vR$2!{l$>Q4:O2g01a:S4;!uV$d!s{&!t;$3S4<g01a_!tM+6!tJ%Q4<Q4:Q1>eO3Q!#@w'`Q!#@r-a!#@r5`!#@r4d!#DE0b!#@o%!#@h$S4=!yF'!zb-!yd9y!yZ2S4>!y]BQ!#AI2?!#A:,!$-#7!#Am1?!s89!$TW=!s$0S4?!s95!#@l$BQ4@!wG%Ag01cH!#Ab,7!#AZ-!sh$!#A<,?Q3!sz$S4B!$0C0!uK>!uN4!$1m$!sm%CO1!s$?S4DQ3<Q4BQ4!yG&EO2S4FQ3D!#5F3!#4V%!z2$S4GQ3z!#=V$4>O4S4H!wq%!{99!u48!s2%i!tW'I!tp;!~9$K!#3O9S4LQ3eQ!#9j'4AO2S4M!#9j&Q!#9e$3dO2Q4MO3dQ!#9P&Q3lQ4A!#9K-!#9-&Q!#9%'!u~$O4O2S4N!#9%&Q3s!s^%4N!#8|$d4Q!#8n8!vN+<O2!vK0!vH%!}g+42Q4BQ1=Q4E!#5D$O!ub:O2!t8,!w6'!sSE4LO2Q!#:n&Q!#:iJVQ3U!#:i%SQ3T!#:i/PQ3I!#:\&4PQ41!sa1!#9[3_O2O2S4Q!#:Y%xQ!#9J$R!#D,Da!#Bv,!sv,cO2S4S!#:S4]Q3vQ3`!#GQ$!#3g1XQ4Q!#3g%!#<%$O4S4T!wR%G!vd&F!vd&!$VK-2!#:A$!#6/$f0O5g01e^Q!vh;4PQ4GQ!uQ'!t/+f0!t-<i231y!t3$3Q4OQ4Kg01gFQ3cQ4J!}N$EQ3e!zK$JO2O5O4O5Q47g01hm!#7]'4=Q4Lg01jT!#7T$!s<%!#QM+3!tT$a!sC$1Q12!u/$H!{6$mQ3mg01lFS4UQ2mQ3mQ10!#B'$4VO1O2!s2&Wg01moS4Xf2O1Q4Xp+01eO1O3g01o^S4Y!$ma0p+01dQ4:!#Um'!x+,fO2S4ZQ3}p!#UB@!#U%;!#l6&L!tR&Q1MQ1NQ1OQ!sa%cO!sM$b!uj$O3Q!$nW'!sC$!$/~,p!#{J$Lf2O1f1f0ONO2S4[!#:Y$i244RNG!#TQ$4i252!#T]%5!#;5$Q1y!w;$21T!uq/5DFREE!uy'`!uy/p+0!#@=$!#Xm$Q3}Q2}Q2!u~$!#XQ`!vIBp!#c&>a!v]3_!v7%^p+01]O3S4\!v`1_!sD,!vj2Bg023GS4]Q1ZQ1NQ4\Q4\O3g023aS4^!s9&!ss+!{>$NQ4\O2O3fcQ48Q10Q21!s+$A!{C&E!t2-f0O4i261z!wN$6fg!#C[%22O2S4_g0248S4`Q21g025bS4a!$r8%Q!$oh%!$GYL!s%A?!s%:6Q2_!#:d8!s$OS4bQ!$tC'O!$Ce$!s5'!u:~!u:%!$IFD!s$D2S4cO2S4dg027NS4eQ1hQ1jO2S4fg0286S4gQ1JQ1hO2S4h!uV$J!sG$Q!s?&k!#c1&!s+%S4i!sK'!sY$jg028RS4kg028nS4l!t/%f1!#Ea&i272Ha!y<$7S4mQ4jQ4k!si'!t'/!sF$ng029RS4o!y~%Q1nO2S4p!sV%!z:&2!sd'!sB$q!s4'oO2S4r!tz1sQ!uh&\!$sA$4tO2S4uQ!u`+4t!u`,gQ1h!s7$S4v!uk3w!u-&!uV%4t!uV,!uP'x!uP0!sh0!sF$yp-0!#7u$Q1Mg02:CS4zg02:oS4{g02;[S4|Q10g02<DS4}!}0$s!s%'oO!zK$~O1S50O2S51Q!sT$Q!sO,o!x]$52!s9'oO2O3S53!~S$<mS54O2Q1QQ4z!~O$2m!s0$g02=YS55!tH%>7S56Q10O1f1Q!s;+US57Q10f2O2S58f2Q!sJ&O4O4g02?3S59!s7$g02?QS5:g02@5S5;!s;'@`S5<Q1vQ1vg02A?S5=g02A_S5>Q!sL&Q!sG'Q!sB$BCS5?!sB;gS5@!ti%CRS5A!u}$bO2S5Bg02D5S5Cg02D\S5D!w4$@O2S5E!ty$E?S5FO7g02E_S5G!t/7f4O6S5HO7Q2;Q1vO1Q5:!sN7Q!tn9Q!ti'FCS5IQ10Q!tT&7O2S5JQ!t}%1eO2S5KO3Q!tz$FfS5L!sR$!sD%hO2S5MQ15!#Ha$3S5NO4Q5FO7S5O!tf_Q!ta&E!t8'!#4p92X!#3L-S5P!s,%QO2S5R!u+$Q5J!ta&!t^,>!t^V!tU%JO2S5S!s}$!to%!vG'2!{S$TO3S5U!t>'!swAUg02GIS5VQ!vq&MQ1=O3S5W!sf&O7O8O8O8g02H0!sp,=O2S5Xg02HRf0f2Q3eQ3ig02IDS5Y!#K7%!s6$df!{p$Q5YO3dg02JP!u9%f1O3O4S5Zi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1pB012;i2<4__x!#Fi$<i2=4__p!sB%=!#3H,HQ1IQ4bf1O2!t[$1IQ1[f1!yo&[Q1k!s;+3Q5Q!sL'H!#6'&[f3!vz&\!#5W$5\Q4v!#tF+!s+212;!s+$<!s+$=f0Q4c!#;O+!#7>$f6p,5USPHI!s-%LOO6i2>7__arith!uc$>i2?7__sat49!s7$?i2@!s7%50!s7$@i2A!s7&1!s7$Ai2B!s7&2!s7$Bi2C!s7&3!s7$Ci2D1H!s1$DO2S5]O6p,3BOT!#@T/1!$y`0Rf0g02JoS5^!ul%0126Q!#@4+4dQ4fQ4iQ4mQ4nQ4pQ4sp-0!wI-!#6H$!#6F&!#6+$Q58f1!#5u+S5_Q!#5q%!}d<!|C:H!|]Y!|L11_O2O3g02L^S5`!#48&!%2Y%2S5a!|a+!#5a85O6S5bO7!~C/!tM@J!#4~$MES5c!t^-aQ!}y%d!#3}+2VO1S5!zl$fO3!}Q'8Q5XQ5Z!|H%!|<%!|3%!|'%!{{%!{s%i2E4__p!x$%E!wa1Hf!{R%Z!s4$[f!v$%f1O3f3!#a-$If1Q2RQ1[f2!{n$Q5e!{c0!{W2!s+$Ef0!#F;Z?!s%Q!$iQ&!s$]!$k105gQ1qO2S5hQ1Y!#B8&!#JM+!%<7%O5!}Z%!}O%!}D%!}9%!|j%!|Q4Q21Q!|M%eQ4_Q5]O6!#d9%25O!#dD&2}O2!}?3!#JI$4SO2f0!}2,8!$$k&!sL%f0Q21!}PX0Q1MQ4zQ4{!#A[%!#Ad14~O2S5iQ53O3O3Q!#AO8!~/'!s+%!#AK%2Q!#A@$3O2S5jO4!~K/!~H[!|_@BQ5C!}n'bO2S5k!#>G'lQ5b!#@4E!tD:!~O96O6!~@F!#>{,!zp%6Q!$nU+S5mO2!ts+n!#A~`!#3G&kQ5RO3S5o!tL$a!#?`3!u%Fd!#3j'O8!#3nHi2F4__x3!s4$F!#<q%!#3t5!#<},2O2f3O2Q1Hf5!#3k$!v+$!#<y&4!#<y$!sH$If3!s9%!#<u$p!#<hGF!#4=2IQ!#VV$gO2!#=%5!s@$f4p!$VG$!#='%8!~DD!};%21O2e!#qa&!}{$`!s?%!}AAQ4uQ4wQ4xQ4y!v:$!#;n2!|O$1O2S5q!|AxS!#Et/S5rQ!zD1!sz:r!y\EVQ!#Ds/!yZA!y-,1Jf0!x`%0!x}+!s?'1O2Q4gf1!#B[212;!#c-$ip!$-]$!w{@B!s+$C!x/%O2O6!#75'!#6w$49!t\$IQ5e!#6o-!x6A!x#4!#5?$!wz,!vM@f!#3-+49O2S5s!#?R'!vT9!tm%!sS&tf0!ug@DQ5t!zZ'4:O2S5uQ4`Q49!z[P!uWC!z<]s!#KrHs!yj2!v:=!#I/&49!#H}$49!yH&!vGB!y00S5vO2S5w!y-1g02MhS5x!#Ae$f0g02NAS5yO3O1!y@hg02OmS5z!vlVsQ5`!#Qa6!$;d4?Q!#tc;5{!#:/'O6!w%=Z!v0&5{O3g02PQS5|!}F%!zKEx!se-!vW$eQ5uQ!w0-!#A1%!#Eg$mf0Q1nO2Q1JO3!w%8o!sW$n!#^%'21O2Q!#^%+m!sE'S5}O2S5~!#9'-!wg5g02PnS60!s{+!t~+1n!%Tj$61O1S62!s<&21Q1[g02QOS63Q1ng02QlS64!tD+65O2Q5}O2O3!tB%g02RIS66!t0+!#_9%!sS$7Q1HQ5~Q4gQ5}!s:$!#5?&g02S0S68!s]0!ta$2S69Q1H!s7&5}!v$%5}!$+^%!se,WS6:!se+61!u8&65!vz&!sM&T=S6;!sM55}Q21!sM'Q47g02TcS6<!u_,=eQ6=Q60!#bm,Q!vF'!s:'[Q!vD$Q64!#c;-6>O2Q1o!vB,Q66!sl0!v5$4r!uY$o!v50Q68!sP0!v$-1o!y&&o!v$0Q6:!sX0!u~+>!u~-Q6;!sK81!#eC%!v#-Q6<!uB0?eQ6?!#A%0!#H9/g02VMS6@Q!#cI&W9S6A!s1&!#IF$}!#Q+&6BQ!#cd2!s%$50!}d$6CO1S6D!s2%EO2O3!#I2/6DO2S6F!s:1CO2Q!t=$Q6BQ5iO3!s$%Q!t_'!t?,6EO!|Y$!s<$!sY+6F!t4+51Q52!se&4{Q5!#J=$O2O2S6G!#Jv%6G!#JM+!#JO:!s+%7Q10f4O2!#JW'5O2O4f6Q!#J[&!#K&56!sQ&6!sQ'!#eC+!#AfC!s=:!#6yV!#6s$!xl$HQ5`Q5S!#6B'S6I!#HII!#L#$8O2S6J!sk$I!y&%XCS6K!wC$H!sK'?Q1bO1S6L!xa$!s;&9O2S6M!#Uv-!#JkB:!#=JXVQ6H!#Jt3!#DX^!su+!u+^!w,LI!vi$J!#Y\$6N!w0+Q!w'3c!v{%J!vp~!vp'CQ6N!vp4!sr]!wd5rO8!u4F!x2:l!#R`:8O6!u#b6M!|=0!usao!us$!#k14!z?C!}f/8!s$/!#_GKFi2G4__x4!s4$Gi2H4__x5!s4$Hi2I4__x!$>X$I!#Ry%!#8m761Q!#A}&S6O!#E:%2!#;{'f6O2f4!#;k-7!#M3+2!#M3$2!#;c1!sl&Q5!#<j+f7!#S]$!sm+!#A_$5p!#Am,f5!#Si0!#Td+6O2f:!#lQ$10f8Q1JO3!#T`%8!#T`$7!sD+7!#<?,!s+J!#Tq6G!s+$H!s+$I!#U'$!#js$6>Q65Q1o!#Ty2Q5}f6f;f<f@fAf}!#T|'!#Ek$>!#@_+!#CV$Pei2J3H1!#jb$Ji2K3H1!#FE$Ki2L2H!xe%Li2M2H!xw%Mi2N2H7!s2$Ni2O2H6!s2$Oi2P2H!#aR$Pi2Q2H4!s2$Qi2R2H!#kI$Ri2S2H!#Q[$Si2T2H!tG%Ti2U2H!tF%U!s+$!#Ki:DQ6P!#a|'p,6UF_ff0p,3UF0fN!#Gl/4gf0!#~y%!#KdG!#W&5!#VxDO!|zJUQ5VQ!#wE'!#UkGI!#ha%eO2!#q^$4g!#qs$20O2S6Q!$%M2;f!#EA%!#pn&!#UdADQ4g!vI$k!#eo-!$1H/Qp!$34$!#ow0!#g[/!#K`&g02Xfp!$9{$!%GK-!#g14!sd/fR!w]b!#57B!#[%-6R!w<Gf0f!v~$S!vs'!u#/1!vpC!uCE!uF6_!uFJ!#ql'!#pC$d!#=8$3!#{V0!#p_1K!#=_&3S6TO!#YR@!#8'-!tz'!zD&2RQ6Qf!$qs%!s7&5[!s7%S6U!zG$!#4o'!zG'!#mt06V!v[AO8!zC'f|Oo!us&!$@J14WQ!$?u/fO1O3Q!$?p6e!$?p8gO2S6WQ4Sp!$<f@!$<M;!$n;$!$?p%f!$?p4d!$;^$cp!$pM$!$;A+S6!u$$d!$</1I!$?s1!%S&%2!$Sw/hO3S6Yf3Q1yf1O6!~S-!s+%4!s+$5f0!vN,4[!vQ03!vQT!vDq!us>3O1f2f1ON!uq&3Q6Yf4Q1yf2!%w~$!u:'5!u:+h!u:<h!xe9jO2S6ZQ4Zp+01!si$!$B\8!uG<!%+_&!t3$i!xe5g!uG%fp+01e!xe1[!sF$!up2LQ1Lf6O1f5f4ONQ1Hg02ZKS6\!t-$f6O2g02[oS6]Q!$O'$!s/~!s/JG!s%$!$Ja$3fE!$xW$!w5/!&,E$!w;+2;O2S6^!s6,7O2f<f;f:f9f8f7f6f5p!#i1&h!vC$!va,p+01d!wU9f4f3!yG$Op!$wP$2\IQ4:O1S6!$E~$Q2<f0!$N-,!$|/$BQ2!$c@$6`!s6$A!s6$!#:=-4_O4S6a!wS%]mS6b!yv$g02_c!z$,O2S6cg02aRS6dp+028!xz228!xQ$27p+026!xz/O2S6eQ4!$ay$f0O6!t9%c?S6f!t/$!sB-4Q!&<Y3FQ1LfGO1Q6ef0O7O!%6z'i2V2m!$Kp$VO2i2W2t!#HA$WO2i2X2t!#H]$XO2i2Y2t!#Hy$YO2i2Z2t!#=V$ZO2i2[2a7!s4$[O2i2\2a!sl%\O2i2]2a!sl%]O2i2^2a!sl%^O2i2_2a!sl%_O2i2`2a!#BQ$`O2i2a2a!#gE$aO2i2b2a!$@X$bO2i2c2t!sP%cO2i2d2t!sP%dO2i2e2t!sP%e!#5j'7!#5j/lO3f8Q1yf6O6f0Q!|H%kf8O2Q!|C~!|CaH!|CE>O2S6g!s6,:!|C9l!ud$p+01j!|R3!|CFbQ!|9%a!|98!|/%!{o$Q!{j&Q6cQ!{T%;!{T3;!{T%:p+029!{T3h!{8&`!{T&Q!{O1`!{O9IQ1LfJO1Q6h!{O1!{I'!{C'!{='!{7'!{1'!{''!z}'!zw'!zq'!zk'!ze'!z_'!zY'!zS'!zM'!zG+!yp~!ypaI!ypE?O2Q6^!yc7m!yh=!ycFc!yc&b!ycU<!yc3<!yc%;!{`%!yc2i!yL&a!yc9a!yc9JQ1LfKO1Q6i!yc~!ycT!#5&%;!#5&-20O3f<Q1yf:!#A0$!y~~!y~ZK!y~EAO2S6j!s6,=!#4p8op+01n!z=8!z3Fe!z3&d!z3U>!z33>!z3%!t{$<!z33k!yt&c!z39c!z39LQ1LfMO1Q6k!z3~!z3N!y_~!y_YL!y_6@!y_1BO2Q6g!yR620!yW=!yRFf!yR&e!yRU?!yR3?!yR%>!{O%!yR2l!y;&d!yR9d!yR9MQ!&YC$Q6l!yR~!yRL!#4W%?!#4W/4O3f@Q1yf>!#4W~!#4WG!ym1N!ym6B!ym1DO2S6m!s6,@!#4N722p+021!z+8!yzFh!yz&g!yzUA!yz3A!yz%@!z-%!yz2n!yc&f!yz9f!yz9OQ1LfPO1Q6n!yz~!yzF!yN~!yNPO!yN6Cf?!yN/EO2Q6j!yA73!yF=!yAFi!yA&h!yAUB!yA3B!yA%A!{>%!yA2o!y&&g!yA9g!yA9PQ1LfQO1Q6o!yA~!yAD!#45%C!#45/8O3fDQ1yfB!#45~!#45>!y\1Q!y\6EfA!y\/GO2S6p!s6,C!#4+8!s'$4!ys8!yiFk!yi&j!yiUD!yi3D!yi%C!yu%!yi2q!yR&i!yi9i!yi9RQ1LfSO1Q6q!yi~!yi>!y=~!y=GR!y=6FfBf!%-n+2HO2Q6m!y076!y5=!y0Fl!y0&k!y0UE!y03E!y0%D!y5$!y03r!xq&j!y09j!y09SQ1LfTO1Q6r!y0~!y0<!#3k%G!#3k/<O3fHQ1yfF!#3k~!#3k5!yK1T!yK6HfDf@!yK,JO2S6s!s6,F!#3b88p!#b|'!yb3!yXFn!yX&m!yXUG!yX3G!yX%F!yd%!yX2t!yA&l!yX9l!yX9UQ1LfVO1Q6t!yX~!yX6!y+~!y+>U!y+6IfEf!&/r+2KO2Q6pf=!xw59!x|=!xwFo!xw&n!xwUH!xw3H!xw%G!x|$!xw3u!x`&m!xw9m!xw9VQ1LfWO1Q6u!xw~!xw4!#3I%K!#3I/@O3fLQ1yfJ!#3I~!#3I+!y:1W!y:6KfGfC!y:,MO2S6v!s6,IO2f?!yG5!#_~$!yQ8!yGE21!yG%20!yGUJ!yG3J!yG%Ip!yS$!yG2w!y0&o!yG9o!yG9XQ1LfYO1Q6w!yG~!yG-!xs~!xs5X!xs6LfHfD!xc,NO2Q6sf@f<!xf3<!xk=!xfF2!xf&1!xfUK!xf3K!xf%J!xk$!xf3x!xO%20!xf8!s=$!xf6YQ1LfZO1Q6x!xf~!xf+!#3#%O!#3#/DO3fPQ1yfN!#3#~!y%2Z!y%6NfJfF!y%,PO2S6y!s6,LO2fBf>!y63!#^=$p!y@7!y6F4!y6&3!y6UM!y63M!y6%Lp!yB$!y62z!xw&2!y692!y69[Q1Lf\O1Q6z!y6~_!~n{!xb1[!xb6OfKfG!xR,QO2Q6vfCf?f;!xU1?!xZ=!xUF5!xU&4!xUUN!xU3N!xU%M!xZ$!xU3{!x>&3!xU93!xU9\Q1Lf]O1Q6{!xU~_!~]&S!~]0HO3fTQ1yfR!~]w!xp1]!xp6QfMf!&@4+2SO2S6!&U$+2OO2!#Wm$!x}1!#\T$p!y/7!x}F7!x}&6!x}UP!x}3P!x}%!s~$N!x}3}!xf&5!x}95!x}9^Q1Lf_O1Q6}!x}y!xQ~^!xQ6RfNfJ!xA,TO2Q6y!#Vt$f:!xD/B!xI=!xDF8!xD&7!xDUQ!xD3Q!xD%!s2$O!xD3~!x,&6!xD96!xD9_Q1Lf`O1Q6~!xDw!~;&W!~;0LO3fXQ1yfV!~;n!x_1`!x_6TfPfL!x_,VO2S70!s6,RO2!#V=$f<!xl/!#Zk$p!xv7!xlF:!xl&9!xlUS!xl3S!xl%Rp!xx$!xl171!xU&8!xl98!xl9aQ1LfbO1Q71!xlq!x@ua!x@6UfQf!&JR+2WO2Q6|!#UD$f=f9!x3,E!x8=!x3F;!x3&:!x3UT!x33T!x3%S!x8$!x332!wt&9!x399!x39bQ1LfcO1Q72!x3o!}q&[!}q0PO3f\Q1yfZ!}qe!xN1c!xN6WfSfO!xN,YO2S73!s6,UO2!#Te$f?f;!x[,!#Y&$p!xe7!x[F=!x[&<!x[UV!x[3V!x[%Up!xg$!x[24!xD&;!x[9;!x[9dQ1LfeO1Q74!x[i!x/ld!x/6XfTfP!ww,ZO2Q70!#Sl$!#6f%!wz&H!x#=!wzF>!wz&=!wzUW!wz3W!wz%V!x#$!wz35!wc&<!wz9<!wz9eQ1LffO1Q75!wzg!}O&_!}O0TO3f`Q1yf^!}O\!x=1f!x=6ZfV!'Tp&p+02\O2S76!s6,XO2!#S5$!#Az%!xJ&!#WA$p!xT7!xJF@!xJ&?!xJUY!xJ3Y!xJ%Xp!xV$!xJ27!x3&>!xJ9>!xJ9gQ1LfhO1Q77!xJa!wvcg!wv6[fWfS!wf,]O2Q73!#R<$!#63'!wi$K!wn=!wiFA!wi&@!wiUZ!wi3Z!wi%Y!wn$!wi38!wR&?!wi9?!wi9hQ1LfiO1Q78!wi_!},&c!},0XO3fdQ1yfb!},S!x+1i!x+6]fYf!&Y$+2_O2S79!s6,[O2!#Q]$!#@}'!x9$!#UX$p!xC7!x9FC!x9&B!x9U\!x93\!x9%[p!xE$!x92:!wz&A!x99A!x99jQ1LfkO1Q7:!x9Y!weZj!we6^fZ!'aA&p+02`O2Q76!#Pd$!#5X+p+02N!w]=!wXFD!wX&C!wXU]!wX3]!wX%\!w]$!wX3;!wA&B!wX9B!wX9kQ1LflO1Q7;!wXW!|c&g!|c0\O3fhQ1yff!|cJ!ws1l!ws6`f\f!&^E+2bO2S7<!s6,^O2!#P,$!#@$+p!#So'p!x27!x$FF!x$&E!x$U_!x$3!&+~$2^p!x4$!x$2=!wi&D!x$9D!x$9mQ1LfnO1Q7=!x$Q!wTQm!wT6af]fY!wD,cO2Q79!#O4$!#4}+p+02Q!wL=!wG95!wG/G!wG&F!wGU`!wG3`!wG%!sv$^!wG3>!w0&E!wG9E!wG9nQ1LfoO1Q7>!wGO!|A&k!|A0`O!{^$yfj!|AA!wb1o!wb6cf_f[!wb,eO2S7?!s6,aO2!#NU$!#?'+p!#R-'p!wy7!wo97!wo/I!wo&H!woUb!wo3b!wo%a!v4&!wo1@!wX&G!wo9G!wo9pQ1LfqO1Q7@!woI!wCHp!wC6df`f\!w3,fO2Q7<!#M\$!#4J+p+02T!w;=!w698f4!w6,J!w6&I!w6Uc!w63!&>#$2b!w;$!w63A!vw&H!w69H!w69qQ1LfrO1Q7A!w6G!{w&o!{w0dO!w$$yfn!{w8!wQ1r!wQ6ffbf!$vi,hO2S7B!s6,dO2!#L}$!#>-+p!#PE'p!wh7!w^9:f6!w^,L!w^&K!w^Ue!w^3e!w^%!w{%!w^3C!wG&J!w^9J!w^9sQ1LftO1Q7C!w^A!w2?s!w26gfc!'uH&p+02iO2Q7?!#L+$!#3o+p+02W!w&=!v}9;f7f3!v}'M!v}&L!v}Uf!v}3f!v}%e!w&$!v}3D!vf&K!v}9K!v}9tQ1LfuO1Q7D!v}?!{U&s!{U0hO3ftQ1yfr!{U/!w@1u!w@6ifefa!w@,kO2S7!'=/+2gO2!#KM$!#=1+p!#N\'p!wW7!wM9=f9f5!wM'O!wM&N!wMUh!wM3h!wM%gp!wY$!wM2F!w6&M!wM9M!wM9vQ1LfwO1Q7F!wM9!vy6v!vy6jfffb!vi,lO2Q7B!#JT$!#3<+p+02Z!vq=!vl9!#YR$2!vl%P!vl&O!vlUi!vl3i!vl%h!vq$!vl3G!vU&N!vl9N!vl9wQ1LfxO1Q7G!vl7!{3&w!{30lO3fxQ1yfv!{3%!w/-x!w/6lfhfd!w/,nO2S7H!s6,jO2!#Iu$!#<4+p!#Ls'p!wF7!w<9!#c6$4!w<%R!w<&Q!w<Uk!w<3k!w<%jp!wH$!w<2I!v}&P!w<9P!w<9yQ1LfzO1Q7I!w<1!vh,y!vh6mfife!vX,oO2Q7E!#H|$!~a,p+02]!v`=!v[9!#WG%!v[%S!v[&RQ2<f1!v[3!%2v$1!tz%!%2s$1!%2s2!vw8l!vw3l!vw%k!v|$!vw3J!v`&Qf1!vw7Qf1!vw7zQ1Lf{O1Q7Jf1!vw,!{,&{!{,/30O3f|Q1yfz!{,%!w=${!w=6ofkf!%,w+3!uq$!wJ'mO2!#Ha$!#;S+p!#KN'p!wQ7!wG9!#`}%!wG%U!wG&TQ2<f3!wG048!&_7%!tr2pflfh!tr,2O2Q7H!#F-$!|h,p+02`!tm=!th9!#Sv%!th%V!th&UQ2<f4!th,!%EG%!y2%5O2S7K!y5,5!y5G30!y5230!y5%op+02n!y53L!xv&Uf5!y57Uf5!y57~!%?v%@O1Q7Lf5!y8'S7MO!'iL0!y>-4O3S7Np!'i1%!%D}+i2f3ms!%7n$f!ut,4!|$/4!|$Ho!|$3o!uq%np!yx$!uq2O!uZ&Tf4!uq7Tf4!uq7}Q1Lf~O1Q7Of4!|$/HQ7KQ7M!ut/!ud,!z$6rfnf!%${+34O2S7!#sJ+30O2!#Hj$!#<7+p!#KF'p!z?7!z59!#`1%!z5%X!z5&WQ2<f6!{w-6f!+5p&7!w=/8!z0H3!z033!w=$32!~D%!w=2Q!v~&Xf8!w=7Xf8!w=6p+01B!z3&CO1Q7Qf8!wC'!t},9!t}H4!t}34!t}%3!~O%!t}2R!tf&Yf9!t}7Yf9!t}:C!t}&DO1Q7Rf9!t}%!y5,D!|'08!&cv$E!yB9vfrfn!y2,8O2S7SQ7P!#B[$!y:,p+02fp!#H~'p+02c!yL-!y89!#O=%!y8%\!y8&[Q2<f:!y83!w+$;!w+H7!w+37!w+%6p+035!w+3T!vm&\f<!w+7\f<!w+:F!w+&GO1Q7Tf<!w+'!t`6!%GU23!%GU$37!te$!t`3U!tI&]f=!t`7]f=!t`:G!t`&HO1Q7Uf=O7O!'i=0!xd-<!xd%I!xd9zfvfr!xd,<O2S7VQ7Sfn!xf1p!#B4'p!#FT'!xx-!xd9!#Hg%!xd%`!xd&_Q2<f>!xd2!vg4:!vg3:!vg%9!{/&!vg/!vM&_f?!vd7`f@!vd:!%Tq&KO1!tD&!%D-23!%D-$3:!tI$!tD1f@!w<%!t>3afA!t>:K!t>&L!t>+!%>a23!%>a$3;!uh%!t>1AO7!xR,L!xR0@!xR%M!xR9~fzf!$^}+3@O2Q7V!#8j$!xQ,p!#:b'p+02lp!#Cs'!xc%!xO9!#N:%!xO%d!xO&cQ2<fB!xO3!vB0cfC!vB:N!vB&O!vB+!%4D23!%4D$3>p+03!%4D1fDO7g02e9S7WQ10Q4_Q!&q2&fF!#3Y,f0O!%OH$6f9Q21!%gC$!sM%!&qV-!+N7$!sq/!zf4!%$s23!%$s$3A!w]&!tl00p+02gfG!'2l%6f6!tK+!t#4!%0723!%07$3@!uy%!{g1!$|l$ffFO6!t}1!w<%!tG%hfH!ul+3!tG,!w_&!si%gfGO4g02eUQ1>Q6_Q4:g02f1Q49Q5v!&}O%!'KP$O4Q1!'69$:Q6_O3!tG$!s4$1>!zf,T!zf0H!zf%U!zf8p!&ww&Cf!'Rt+3H!#I8,3DO2!#4`$!zz,p!#8>'p+034p!#<S'p+03!$yl:!#:i%!zv%l!v=%kQ!+T;2!vJ$2g02gZ!zg43E!zg%3F!%^m33!%#{$3Cp!x}$!wp-S7Xp!#6A&gO8g02iOQ13g02ikQ7XO1O2Q7WQ2m!sV$!xw&!$zx23!$zx$3D!t2$!xw3!sa'!ye+f0!xI&kfKO6i2g1l!uN$gf!s`+g02kUS7Y!t'$!t%,!sE'f0O5!z`1!s?&!t#&jfJ!z5%!u-1F!u-3F!u-%!t0%!u-:!~q7V!~q&WO1f0fLO!%Zd$gf6!tV+!u1%F!t+,!u1+1!u1$!s|7U!s|&VO1!sT+KO7g02mKg02oCS7Z!ug6O4S7[!yL%Lg030lS7\!v6:lfLf1f4O8Q10g032`f0O1g034PS7]Q1!&^C4?!&^'6!s27!+GE$S7!&V-+7!&}=%S7!&{5'S7a!&CF,7b!&M=+1[Q7b!&_f527O1S7cO1S7d!sa+2S7eO!&N,,!'<r4!&`%7!&E64d!t\/f!s3,!s7%g!s/'h!s:,i!u%1i!'>l&O2S7j!tb$!wi8f2O5S7kf!&$k&7b!&%{+!uB%g034jS7l!y+/3uspp,6DRV_CI!yp,b!&GZ<!u_-!wE'O1S7m!s,%n!uV1of3g036US7p!&C^$!+SB$O2S7qQ4g!s4%Q1\Q5P!uW%rQ7]Q1ZQ4VQ3q!%t^%!+Mv;!wL1!x+'S7s!s,%t!tZ/O!{&$u!s|,7bQ7oO4S7vO3S7w!tF6!tC/!wg/x!t]4!tN%g!t>1S7yO4S7zQ!t0%{!t0B!uJ81!|'26Q6LO1S7|O1S7}O1S7~O1S80!u`2!tT/8!y]$8!',I&!'D8$S82O2O4S83!tl%84!tlF?!s/4!s2$!tL%S85O1S86!tF,!+r|/S88!tU$8Q82O2S89O4S8:!tK&;!tKC!t?$!sw1Q88O4S8<!si&=!siF!}\186O1S8>O!vN2!'0j>?Q!sV7S8?O4S8@!tX&A!uCH!xJ0?Q85!sp%BO1S8!wh&D!tc@?Q!sG1O4S8E!tQ&F!tQL!s82!s5-!#6d,8G!s1,H!tB0!s9$!&o:=!ua-!sk,!sh5JO4S8K!u3&L!zHU!|B2!s2'!+V7-S8M!tF5N!s3,!v>3!sB/O4S8O!tl&P!y~Q7!'6E5!uD3!#:O-O4S8Q!t9&R!t9,7v!s:&S!tM67o!v>6!#7/0O4S8T!si$!y0I!si%!#7y$8U!u3=!xH%U!t93V!t9H!t?/?Q8B!sl0!t;9!xT5!t{+!+`5%O1S8!&uX84S8X!tfK!|$1!sw5S8YO!tn'?Q!s3%O4S8Z!w&K!u92!#4K16Q7|!tA5!+aS3!}-:?Q!sQ5O4S8\!w\T!s85!s+/]!t34!s$2S8!sI$!vD'!sV%4S8^!wMT?!t`4?Q7}!t6,!'BL1S8!},+!sz-?Q!s=,O4S8a!tUN!y#2!t>0S8!#3n,!xX3!sB/O4S8c!wKP!#@Q2!x`:!sR%s!sR1!t@'d!t@N6!w-7cO1S8e!t'6!s$$!ta=!vX2?Q3!+gt$8!#G+'S8g!sw44S8h!#3EU!s/+!txQ!};4!'{W+S8i!sj44S8j!tk;8?!z~<8C!sp7k!w_T!s%2!uu2!t}5!s$6!wu@!t=1!#Kt2!s$1S8lO4S8m!wrQ?Q!vt5!sQ<!s8238O1!s$<4S8n!vnS!z<5!v<F?Q8!v6=4S8o!y6<l!wBK!#@94!t11p!t1%5|!#ux&!s$;S8qO2S8rO2S8sO2S8tO2S8uO2S8vO2S8wO2S8xO2S8yO2S8zO2S8{O2S8|Q7qQ7rQ7pQ1YQ1HQ1`Q5hO2S8}Q8|Q1YQ8}!sC$!'#&%3RO2S8~!&~>$3RQ5mO2S90Q8|Q!s<+S!s<&1!s_&7bf9O2S92Q4gf9Q7eO2Q8|Q!s6%:!s6%7p!tH%!tC$!s/$7pQ5gQ1qQ8|!s/&7p!,9T%8|!s/%g0372S93Q7wQ8{Q93Q7{Q8zQ93Q84Q8y!s/$;Q8x!s/$=Q8w!s/$AQ8v!s/$FQ8u!s/$LQ8t!s/$PQ8s!s/$RQ8rQ4]Q8SQ8qQ3eQ4VQ7vO!&fs%!s$3pB012K!s+$Mf0O!&6%$L!s+$S!s6+M!s+$Nf4!s6&O!s+$Pf6!s6&Q!s+$Rp+033!s9&S!s+$T!'6:-012U!s+$Dp,2HTO5Q4^!tk%Q1M!s/$u!s/'z!s/&83!s/':!s/'<!s/'@!s/'E!s/'K!s/'O!s/'Q!sw'!t1'8T!s/'V!s/'X!s/'Z!s/'\!s/'^!s/'a!s/'c!s/'d!s/'h!s/'j!s/'k!s/'m!s/'n!s/'o!s/'pQ1QQ4VO1!w\9!s$CS94O3e!v^+g037LS95O3ef0O!&L}$7f0O!'\;&7i!#Y],!#Z=%!#YXFxQ7yf3Q7p!|y'!#37&7uQ7zO3S96!s:-z!s:&7!s:,83!s:$!s7-:!s73<!s73@!s73E!s73K!s73O!s73Q!s727v!sH3T!s73V!s73X!s73Z!s73\!s73^!s73a!s73c!s73d!s73h!s73j!s73k!s73m!s73n!s73o!s73p!s7%!#7ED!s$5S98O2S99O2S9:!#7&/8}Q9:!#6w+8~Q90Q9:!s/$!#6P'i!#6P$;!#6P%jO2Q9:Q!s6%:!s6%!#6P'9:!#6P29:!#6P29:!s/'3Q96Q99Q4]Q97Q98!#5R&z!#5R$!#5@~!#5@JzQ!}o0zQ!}j$!&`px!'Vl[7iO2S9<!'Wk0!&rqE!&ZZ$9<!'-O,7!&_P$!&s1'!&t&C!tlFxO2!tiU!sa%y!'/O+!':>M7if0!#6<$0!#6<&!s?&x!#i|+!t&$!&c\1f8f5O2S9=!&\-A!#7W,n21110!s#$2!s/$!s'$!sF%i2h1!'gO$hp+02iO6Q1RfLO1g039F!#7\&p+02mfMg03;I!#o\1mfMf2f5O6f7!$Ev$Ip!%+s&!%}O%:Q1SfMO1f0Q1Sf!+f-&AQ2>fO!#|k31HQ!,G&^O!,Em1O!$71%EfOO!,<q&O!,Ku4!#z\&Z!#z\/N!#z\$[!#z\;Mp!'sd&!$Tf+3NO2S9!%uS+3JO2p+01Af|fxft!$CS$f!$+<$p!$+%'p!$-i'p+03!%\w:!$Cw%OOp+032Q4!s]$1Q2<fP!$5l7Q!v}8BQ2>fR!v7&!w+XR!w+2!ss'EfR!w++R!,O{<S!s3&!,GH0!s<'EfS!sk+S!,OD6p+01^!wo0R!'w?%!wo<Q!wt,!w_,RO2S9?Q9!'ve$!wj4p!$&['p!$,T'!w|-!wh9!$Hc%!wh%6!wh&5Q2<fT!$@h7U!wM_V!wM2V!v`+V!v`+V!,OWjW!t;&!,I-&W!t1+W!,OM4p!'VP$!wi-V!+#d'!wi:U!wn,!wi,VO2S9@Q9?!|w,!wn2p!$$M'p+03Bp!$0Y'!x$%!wl9h!wn%!wl%:!wl&9Q2<fX!wl3!vJXY!w_2Z!w_+Z!vT+Z!,Oc;[!sT+!,JU+[!,Oc2p+01f!w$0Z!w$%g!w$<Y!w,,!w$,ZO2S9AQ9@p!#4~0!w,0p+03Hp+03Gp!$&V0!w?%!w'9l!w,%!w'%>!w'&=Q2<f\!w'3!up']!up+^!up+^!,O|3_!sB+_!,O|0p+01j!v20^!v2%k!v2<]!v7,!v2,^O2Q9Ap!#3>0!v43p+03Lp+03Kp+03Jp+03I!vF-!v29!#8K%!v2%B!v2&AQ2<f`!v23Efa!u^+b!u^'g03=E!+|2,;!s/%_mon!'?6%!,PQ\p+03_p!&J_&d!wt$O@!,Q[n!t'$O<f0!s{snO<!y2$!wu$o!#;;/!,E-'!sA5!,=j/o!,6@4o!,/4>o!zM&d!s3$!+y~5o!+s~1o!+n>1oO!+hn,o!+hn6o!+hn620!+hn220!+s~:!s$/!|0+20!|00d!|0$21!|0<cp!+4a&!%$$+3dO2S9!$w8+3`!#@r$Wp!&un&Op!&uN&!$=8&fzp+03Rp+03Qp+03Pp+03!{n$Np+03M!|@:!$=R%!|@%H!|@&GQ2<ff!|@3Q!u?&!xl:22!xl<22!xl422!xl>22!xH-22!xl522!xl122!xl122!xl-22!xl622!xl83!xl43!xlI!sg+!u{=3!u{53!u{?3!uW/3!u{63!u{23!u{23!u{/3!u{73!u{84!u{44!u{E!{g,4!{g0h!{g%5!{g<g!{l,!{W,hO2S9CQ9Bp!+?z&!{b?p+03Vp+03Up+03Tp+03S!{t-!{`9!$F6%!{`%L!{`&KQ2<fj!{`85!xH=6!xH56!xH?6!w|/6!xH66!xH26!xH26!xH/6!xH76!xH87!xH47!xHG!se+!u^57!u^?7!u:/7!u^67!u^27!u^27!u^/7!u^77!u^88!u^48!u^C!z~,8!z~0l!z~%9!z~<k!{',!z~,lO2S9DQ9Cp!#8+'!{'Ap+03Zp+03Yp+03Xp+03W!{=-!{%9~!{'%!{%%P!{%&OQ2<fn!{%89!x-5:!x-?:!wb/:!x-6:!x-2:!x-2:!x-/:!x-7:!x-8;!x-4;!x-E!sc+!uI?;!t}/;!uI6;!uI2;!uI2;!uI/;!uI7;!uI8<!uI4<!uIA!zO,<!zO/40!zO%=!zO<o!zT,!zO+40O2S9EQ9Dp!#?Z0!zT?3^p+03]p+03\p+03[!zc-!zO8p!#?q&fv!zR%T!zR&SQ2<fr!zR8=!wt?>!wP/>!wt6>!wt2>!wt2>!wt/>!wt7>!wt8?!wt4?!wtC!u45?!th/?!u46?!u42?!u42?!u4/?!u47?!u48!,b732!,b7?!z$,!$wc/44!z$%A!z$;23!z,,!z$,4O2S9FQ9Ep!#=s0!z,?3bp+03ap+03`p!#M>%!z<'!z$<!#Fx+!z'%X!z'&WQ2<fv!z'1!wb4A!w>/!,aj52!,aj12!,aj12!,aj-2!,aj62!,aj72!,aj32!,aj?!su,!,a#52!,a#12!,a#12!,a#-2!,a#62!,a#72!,a#32!,a#=!yU,!$u5/4!$u5$2E!yU<7p!yZ+!yU,8O2S9GQ9Fp!#<J0!yZ?3fp+03ep+03dp+03c!yi-!yU<!#Dp/!yX%\!yX&[Q2<fz!#4]2!u~$E!wL6!,`[12!,`[12!,`[-2!,`[62!,`[72!,`[32!,`[=!ss,!,_o12!,_o12!,_o-2!,_o62!,_o72!,_o32!,_o;!y%,!$uR/4!$uR$2I!y%<;p!y-+!y%,<O2S9HQ9!ws$o!y-I3jp+03ip+03hp+03g!y=-!y%<!#Bs2!y+%`!y+&_Q2<f~!y+8I!w92!,_A12!,_A-2!,_A62!,_A72K!w94!,_A;!sq,!,^X12!,^X-!sx%!tK3!,^X72!,^X32!,^X9!x\,!$u\/4!$u\$2M!x\<?p!xa+!x\,@O2S9IQ9Hp!#9X0!xa?3np+03mp+03lp+03k!xp-!x\<!#A$2!x\%d!x\&c!,2g4!x_-M!w&2!,]|-2!,]|62!,]|72!,]|32!,]|9!t9,!,]B-2!,]B62!,]B72!,]B32!,]B7!x;,P!x;0D!x;%Q!x;<Cp!x@+!x;,DO2Q9Ip!#8;0!x=?42p+041p+040p+03o!xL-!x8<!#?82!x8%h!x8&g!x8&G!x83!vm$Q!vm/!,\^62!,\^72!,\^32!,\^7g03?6!vo&Sp+04Gp!&4i$!vd:Fp!&6B&!#{%+4GO!$vr+4CO2S9Jp!&RS&6p!&qI%!'+^$jp!'QL&bp!+om%45p+044p+043!w$3!vq<Zp!'Vp&Rp+01!$wA$3k!vq&j!vq&!$wE,S9Kg03@g!$9X43TIDp!#r>N!'g9$1!+Y1%LO!+Y9+!-P7%!vf,p,1L!$%{-S!to%!ve0!vK~!vK:!#41/1Jf_fsf[g03BX!s6%lO2fmQ48Q4UQ1Up+04FO1!s3$Tp+01Kf0O2i2i1spB012ig03DRQ7[!#4~$!w=$!$u;:!sF&fnfqO8!t&-10Q7!$u:&88!$/A+89!#3c&!$uS;?Q!$e259L!sj,1[Q9LQ1\Q2UO1S9MO2S9NO2O2S9OO2!tF0!$0H'!tF09L!s?,!s`%Q!$s5,88!$@V+!s]&!$@VF88Q89!$@V:8:O3S9!$da,7z!s:&Q!$;v,3!s:&!$cv,8:!s:&!$cv,8<!s:$!s7-@!s73E!s73K!s73O!s73Q!s727v!sH3T!s73V!s73X!s73Z!s73\!s73^!s73a!s73c!s73d!s73h!s73j!s73k!s73m!s73n!s73o!s73p!s7%!$@\RS9TO2S9UO2S9VO2S9WO2S9X!$@b3X!$P[44OO2S9Y!$PE$4O!$PE%ZQ9XQ!s<+P!s<&[!s_&88!$A1$\!$A1$89O2!sV$!s6$:!s6%!$A1+X!$A13X!$A13X!$A1,PQ9W!s/$QQ9V!s/$RQ9UQ4]Q9SQ9T!$AC%8:!$Oo+pB!$AGo40!$AGT8:!$AG/8:Q!$L3<9L!~[,!~y'!~[GIQ8J!~[<KO3S9]!s:-z!s:&^!yu-3!s:&_!s:-:!s:&`!s:-<!s:&a!s:-@!s:&b!s:-E!s:&c!s:-K!s:&d!s:-O!s:$!s7-Q!s727v!sH3T!s73V!s73X!s73Z!s73\!s73^!s73a!s73c!s73d!s73h!s73j!s73k!s73m!s73n!s73o!s73p!s7%!~gKS9eO2S9fO2S9gO2S9hO2S9iO2S9jO2S9kO2S9lO2S9m!~s4m!~s,9YQ9ZQ9m!s/$!~L'9L!~L%n!~L%9NO2!sI$!s6$:!s6%!~L,m!~L4m!~L4m!~L-]Q9l!s/$^Q9k!s/$_Q9j!s/$`Q9i!s/$aQ9h!s/$bQ9g!s/$cQ9f!~p$dQ9e!~p'K!$[a4!~x~!~xLK!~x1K!$MA~!$MA[9LO2S9o!$MAZo!sm'M!$M<r8I!$M<[8J!$M<Q9O!#B}&I!#C\,!+N<,!$L~$Q!$LvB!sl,3!sl%3!sl&e!$M8ID!s+$hp+03dO7!#Fq$2TO1g03FI!#JB$+04Fp!&ks$O6g03H>!#GK$WO2fVp!-I%%HTg03J:!#Jc$!$-b/!s40R!s1%!s:-O2fQ!+/qd!xc96R!+03Pa!+03,!+/g'!+/iPHQ6SQ!+/o+f1!+/n%6U!xJ&!+/_'Q!+/JC7fIfEf1Org03K`!,A#$2SQ1!#O#-+02SO3Q9KO4eO7i2j3_H!%LD$ji2k4RG0!%ue$k!tX%n2!xj%01012!y%&!xv%i2l3_H!#4u$l!sSEm3_H!t$%m!sSEn3_H!'x=$n!sSEo3_H!s3%o!sSEp7RGimsh!tY%p!sW'1!sW<q6RGimg!sV%q!sVEr2_H!s2$r!t[Es6RGstk!t&%s!sV?2!sV$t4RG2'!s4$ti2u3GU!wE%ui2v3SE!s3%v!sn+0!tF;w3AS!sS%w!sSEx3FR!sS%x!sSC!wK2!sL?r!sL?!ud%y3BA!+C`$yi2z4ATX!s4%zi2{5HEAP!s5%{i2|4HPR!s4%|i2}2ND!s2$}Q6_f0O6!sw'~4HS!s[&~!sS&303ST!s9$3!tl%{!s+$~!u:H|!x|CpB0130!xvD313MI!w%$31!sSCf|f!,d;&D!tM20!t#522m!s~%2!sR%i331x!t'+!sW$133!sW-42w!t'$34!tW2!sR652w5!sR$5!sRE62w4!sR$6!sRE72w!u'%7!sRE82d7!sR$8!sRE92d!uR%9!sRE:2d!uR%:!sRE;2d!uR%;!sRE<2d!uR%<!sRE=2d!~x$3=!sRE>2d1!sR$>!sRE?3rb!s3$3?!sSE@2w!tS%@!sREA2w!tS%A!sREB2w!tR%B!sREC3LE!tS%C!sS7!s/%i3D2PO!sL$Di3E4SO!#5f$3E!sZ=!t/%!s+$fi3F4RNG!t6%Fi3G2s!s2%Gi3H1un0113H01010!#:7$hQ1!+Do-!+D{CiO!+?<H!+?/p!+>^=!+DE,!uG$!v+%!#>I$5!,O}$!&LF$!&1M$tQ!+Dg3gO3!+DdC!s+$heO;O5ODi3I3sfEpB213IOD!%\x%ri3J3RG!x}%J!wt2!#6+5K3RRB!sS$K!sSEL3RRF!sS$L!sSEM3RRS!sS$M!sSEN4RGfs!sT$N!sTEO6!#?^$!sV$O!sV'!#?,;3P5RGimg!sU$P!sUEQ5RGtop!sU$Q!t\ER5RGstk!sU$R!sU?2!sU$S3GU!~8%Si3T3SE!s3%T!s`+!#>{:3U3AS!sS%U!sSEV3FR!sS%V!sSEW3MI!sS%W!sSEX3ST!sS%X!sS?!#M7$!{P$d!-qc2cO!,zH/fg!,Y2&O5fe!#se'f`!~$+!//0$!#sN$ff!#sX&fbO2!/@C:fPf!&RQ:!/Gn%OOfJQ2:fIQ2<fH!#v^-ei3Y2G!#:R$Yi3Z2G!#:2$Z!v;E[2G!#6$$[!sRE\2!#5x%\!y{E]2G!w:%]!yxE^2RK!sR$^i3_2RG!s2$_i3`3SO!}u%`i3a2B!tK%ai3b4ATXR!s4$bi3c3HP!t:%ci3d2C!s?%di3e2mm!s2$ei3f2fc!s2$fi3g1!s|%!|o$2W!s+$X!s+$Y!s+$Zi3h3x2!v6%hi3i3x2!tJ%ii3j3x2!t<%ji3k3x!#69$3ki3l3x19!s3$li3m3x18!s3$!tQ$2!,lv$\!s+$]!s+$^!s+$_!s+$`!s+$!$yq$!-&q$!t{$2d!s+$ei3n2!,Se$3ni3o3ca!~K%oi3p1A!s1$pi3q4buf!s?%qi3r3RN!vh%r!sk$ii3s4code!s:$so").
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
