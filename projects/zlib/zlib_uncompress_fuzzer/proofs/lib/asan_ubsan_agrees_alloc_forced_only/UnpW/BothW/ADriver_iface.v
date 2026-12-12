(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad STree Stdio Driver Adapter AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import CTree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import CMonad CMonadX ProgAC.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require AdapterC DriverC HarnessC.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg RtCells AProto AMalloc_iface AUri_kit AHarness_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import F_syscalls StdioFiles Stdio_kit MonadF AExit F_module_dtor.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Export AF_atexit.      (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import CProto CProtoX.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ADriver_iface () := KReplay.lz_vm "##mVC:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5BothW9AF_atexitHfuncs_on_exit_specA_stmtI47Corelib7Numbers7BinNums1Z00I9!tqySpec<AsanProgDeps3APS00C!t=zLibA5ExecF9footprintI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00!v^,4Init9Datatypes9Empty_set00C;!xX~!xX$=ADriver_iface7CANSEC18aat!x_$!tt25Logic2ex00I45stdpp9bitvector;definitions2bv00K!y9=N02!sD=8positive!sKI3C!wX:5!wH$7Prelude5bvmap!swG1!wb<6option!x+4!v6%3and!sA:2eq!zd|3Lib6MState2MS!t3~5Frame3mkRC!xk@7Z_to_bv!z|~!z|AAEXIT_PCK!x6C2!vLz6Common8PropExec7seg_rom!#7`~!#7`$4BImg5bsegs!t;~!t;&=F_module_dtor9mdtor_pre!zB~!zB&stk!zBA;bv_unsigned!t]~4Step8rw_cells!#5G=Z!#4z-!zL24list02I!vT~Cells4cell00K!t6~!t6-!ufC1!vL@1!tt~!tt/4!#B'~!#B'28atx_exit!uS~!uS/1!uS~!uS&5AExit6RSTDIN!t=~!t=0;stdin!}&%!tB~!tB&:StdioFiles;stdout_fil!#5;z!#Fa46aps_so!u_~!u_9err!u_%!tG~!tG&F_syscalls7got_ssp!tC~!tC59ssp_guar!#8y~3Mem7mem_invC56Stdlib6ZArith6BinInt1Z2lt!sB>e!sB<3sub!}4~!}41MDTOR_DEPTH!#N7~6Shadow5KHIGH!#OH~!#OH$3rng!#I2+5Lists7ListDef6Forall!#Nt=4prod00C!sF;3fst!sC=snd!x+~!x+07!x+%W!t>~!t>&6MonadF4rng0!zw=pow!tY~!tY&8AUri_kit6implMA!#7b~6!#KY$:exit_model!t<~c5ProgA3ASt!#:-~!#:-/:AAllocAsan!uP~!uP'ioAC!#SX68eq_ind_r!#41~6ITreeA@implF_epost_mono!#Hy~Nodes4node!#]n~bA6!t7$A8at_nodeA!~o~!~o'AProto6fstepS!}:~!}:'4io_S!{~~!{~17aset!#C/~!#C/'!#6X%5postF!#U=~!#U=6Aa!#g0'_closed!#[-~!#[-><aps_get_set'!tS~!tSEs!tS~!tSPget'K!#@2@1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Definition AMAIN_PC : Z := 0x8c4a8.           (* [comment removed for export] *)
Definition ASTAGE2_RET : Z := 0xbd5a4.       (* [comment removed for export] *)
Definition AEXIT_PC : Z := 0xbdca4.          (* [comment removed for export] *)
Definition ATARGET_ALLOC_INIT : Z := 0x8c76c.
Definition ATARGET_ALLOC_COUNT : Z := 0x8c770.
Definition ATARGET_RUN : Z := 0x8c778.
Definition AEMIT_PRINTF : Z := 0x8c900.
Definition AFUZZ_INIT : Z := 0.               (* [comment removed for export] *)
Definition AGOT_FUZZ_INIT : Z := 0xd2008.    (* [comment removed for export] *)
Definition AINIT_FLAG : Z := 0x60c1d0.        (* [comment removed for export] *)
Definition AAEF_ARGC : Z := 0xd5968.         (* [comment removed for export] *)
Definition AGOT_STDERRP : Z := 0xd2000.      (* [comment removed for export] *)
Definition ASTDERRP : Z := 0xd1298.
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition ASTAGE : Z := 0x5fc1d0.
Definition astage_len_sig : { n : nat | Z.of_nat n = 65536 }.
Proof. exists (Z.to_nat 65536). apply Z2Nat.id. apply Z.leb_le. reflexivity. Qed.
Definition ASTAGE_LEN : nat := proj1_sig astage_len_sig.
Lemma ASTAGE_LEN_Z : Z.of_nat ASTAGE_LEN = 65536.
Proof. exact (proj2_sig astage_len_sig). Qed.
Definition RSTG : region := mkRegion 0x5fc1d0 0x60c1d0 0x5fc1c0 0x60c200.
(* [comment removed for export] *)
Definition ASTG (m : amem) : Prop := exists sj, rw_cells bsegs m ASTAGE [CB ASTAGE_LEN sj].

(* [comment removed for export] *)
Definition ATARGET_RUN_STACK : Z := 80 + AHARNESS_STACK.

(* [comment removed for export] *)
Definition RFMT : region := mkRegion 0x10000 0x22740 0x10000 0x22740.
(* [comment removed for export] *)
Definition rodata_sh0 (m : amem) : Prop :=
  shadow_bytes m (shad 0x10000) (shad 0x22740) (fun _ => 0) /\ wr_at bsegs m (shad 0x10000) (shad 0x22740 - shad 0x10000).

Lemma rodata_sh0_rclean : forall m, rodata_sh0 m -> rclean m RFMT.
Proof.
  intros m [SB WR]. unfold rclean, RFMT, shclean; cbn [r_lo r_hi r_rlo r_rhi]. split; [|lia].
  split; [| split; [unfold hull64, KEND; lia| split; [exact WR| unfold app_blk, KLOW; lia]]].
  destruct SB as (_ & _ & SB). split; [lia|]. split; [lia|].
  intros G Hlt Hlo Hhi. exists (Z_to_bv 8 0). split.
  - apply SB. rewrite !shad_div. change ASHOFF with 0x7fff8000. lia.
  - left. reflexivity.
Qed.

Lemma rodata_sh0_fmt : forall m A n, rodata_sh0 m -> 0x10000 + 64 <= A -> 0 <= n -> A + n + 64 <= 0x22740 ->
  shadow_bytes m (shad (A - 64)) (shad (A + n + 64)) (fun _ => 0).
Proof.
  intros m A n [SB _] H1 H2 H3. eapply shadow_bytes_sub; [exact SB | |]; apply shad_mono; lia.
Qed.

Lemma rodata_sh0_frame : forall W m m', rodata_sh0 m -> munch W m m' -> wmono bsegs m m' -> appW W -> rodata_sh0 m'.
Proof.
  intros W m m' [SB WR] MU WM AW. split.
  - eapply shadow_bytes_munch; [exact SB | exact MU |].
    pose proof (appW_shadow_disjoint W 0x10000 0x22740 AW ltac:(lia) ltac:(unfold KEND; lia)) as D. exact D.
  - eapply wr_at_transport; [exact WR | exact WM].
Qed.

(* [comment removed for export] *)
Definition rrng_fmt (RNG : footprint) : Prop := rrng RNG RFMT.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition drv_img_ranges : list (Z * Z) :=
  [(0x10000, 0x22740);                      (* [comment removed for export] *)
   (0x60c1d0, 0x60c1f0);                    (* [comment removed for export] *)
   (RSTDERR, RSTDERR + 232); (RSTDOUT, RSTDOUT + 232); (0xd5ab0, 0xd5ab8); (0xd5ba0, 0xd5ba8); (0xd5c90, 0xd5c98);
   (0x67d428, 0x67d880);                    (* [comment removed for export] *)
   (0x65cc90, 0x65cc98); (0x67cd78, 0x67cd80); (0x67cd88, 0x67cfa8); (0x67cfa8, 0x67cfb0);
   (0x67cfc8, 0x67cfd8);                    (* [comment removed for export] *)
   (0xd5cc0, 0xd64c8); (0xd6510, 0xd6511); (0xd30e0, 0xd30e8);    (* [comment removed for export] *)
   (0x16ba20, 0x16ba21); (0xd7390, 0xd7394); (0xd7430, 0xd7438); (* [comment removed for export] *)
   (0x22760, 0x22780); (0x22840, 0x25300); (0x22da0, 0x246a0);  (* [comment removed for export] *)
   (0xd5ba8, 0xd5c38);                    (* [comment removed for export] *)
   (0x5fc1c0, 0x60c200);                (* [comment removed for export] *)
   (0x246e0, 0x24860);
   (0x25340, 0x25400);
   (0x60c200, 0x65c200)]%Z.                (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition aat_exit (code : Z) (s : APS) (RNG : footprint) (ms : machine_state) : Prop :=
  exists (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo t : Z) (cdt thr sec : byte) (tm1 dso guard : word),
    ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AEXIT_PC) fc None m (seg_rom bsegs)
    /\ mdtor_pre m
    /\ stk bsegs m lo (bv_unsigned sp)
    /\ rw_cells bsegs m 0x65cc90 [C4 (Z_to_bv 64 t)]
    /\ rw_cells bsegs m 0x67cfa8 [C4 (Z_to_bv 64 0)]
    /\ rw_cells bsegs m 0x67cfc8 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1]
    /\ atx_exit m                                            (* [comment removed for export] *)
    /\ rw_cells bsegs m 0x16ba20 [C1 (Z_to_bv 8 0)]
    /\ rw_cells bsegs m 0xd20a0 [C8 (Z_to_bv 64 0xcdf70); C8 (Z_to_bv 64 0xcdf60)]
    /\ rw_cells bsegs m 0xcdf60 [C8 (Z_to_bv 64 0x8cb20); C8 (Z_to_bv 64 0x3bfd0)]
    /\ rw_cells bsegs m 0xd6510 [C1 (Z_to_bv 8 0)]
    /\ rw_cells bsegs m 0xd1370 [C8 (Z_to_bv 64 0xbdb88); C8 (Z_to_bv 64 0)]
    /\ rw_cells bsegs m 0xd30e0 [C8 dso]
    /\ rw_cells bsegs m 0x67d430 [C8 (Z_to_bv 64 0)] /\ rw_cells bsegs m 0xd5c90 [C8 (Z_to_bv 64 RSTDIN)] /\ rw_cells bsegs m RSTDIN stdin_cells
    /\ rw_cells bsegs m 0xd5ba0 [C8 (Z_to_bv 64 RSTDOUT)] /\ rw_cells bsegs m 0xd5ab0 [C8 (Z_to_bv 64 RSTDERR)]
    /\ stdout_file m (aps_so s) /\ stderr_file m
    /\ rw_cells bsegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells bsegs m ssp_guard [C8 guard]
    /\ mem_inv bsegs m
    /\ tp = Z_to_bv 64 RTP /\ a0 = Z_to_bv 64 code
    /\ 0 < t < 4194304 /\ lo <= bv_unsigned sp - 48 - MDTOR_DEPTH /\ KHIGH <= lo
    /\ rng RNG lo (bv_unsigned sp - lo) /\ rng_aimg RNG /\ Forall (fun iv => rng RNG (fst iv) (snd iv - fst iv)) MDTOR_W /\ rng0 RNG
    /\ bv_unsigned sp < 2^47.                                    (* [comment removed for export] *)

(* [comment removed for export] *)
Lemma aps_get_set' : forall (s : APS) so, aps_so (aset_so so s) = so. Proof. reflexivity. Qed.
Lemma aps_set_set' : forall (s : APS) so so', aset_so so' (aset_so so s) = aset_so so' s. Proof. reflexivity. Qed.
Lemma aps_set_get' : forall (s : APS), aset_so (aps_so s) s = s. Proof. intros [a b]; reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma aexit_from_aat_exit : forall (FOE : funcs_on_exit_specA_stmt) code (s : APS) RNG ms (Q : Empty_set -> APS -> footprint -> machine_state -> Prop),
  aat_exit code s RNG ms -> implMA RNG (exit_model (ioA AAllocAsan) code) s Q ms.
Proof.
  ltac2:(KReplay.run1z (kr_t_ADriver_iface ()) [] "#7Qcp%1p%2p%3p%4p%5p'2p'3g0000g0025S1!s-$SS11g004BS12g005nS13g0075S14Q11Q12Q13p-0pB100!s+6g007Zf4f3f2f1O4g009[S15g00:5S16g00:XS17g00;6S18Q!s%1g00;[S19O1O1O1S1:!s,%;O1S1<O1S1=O1S1>Q1>Q15Q!s/~!s/~!s/zg00<@Q!vx$<lS1?!vo$!vg$S1@O1Q1>O2S1AQ1A!s\$6Q17Q1;!sF%BQ1B!sr%g00=Q!sD':O1S1CO1S1DO1!xM%S1EQ1E!sR$0!s%$!s//D!s%$!s/8!u,9g00>3S1Fg00>NS1GQ13f\g00>hS1Hg00@MS1IfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;OOf:g00B2S1JQ1=g00BXO2S1Kf9g00DYQ1>O1S1Lf8g00E;S1Mg00FjS1NO1O7S1OO3Q!to$HWS1Pf8O1!s5%JQS1QQ1Nf8f7g00L6S1RQ1=f!t'$SO4S1T!sO%L`S1U!sO$g00NIS1V!{Z1?!s/7!s22?!sG4!xG&WO1S1XO1S1Y!|A%!s$/S1Z!s;5O1S1[g00NgS1\g00OGS1]g00PoS1^Q!vB$f6O2O1g00RWS1_Q1]O1O3S1`O4S1aQ1FQ!uF&Q!uA0?!s+1?!u21!s;2YO1S1b!t`,c!to1d!u&5eQ1\Q1]Q!ts'g00S7S1fO2S1gO1Q!tw-hO4S1i!twB!s/%!t76j!t7%g00SUS1kf5O1!tI'kf4!s3/3!s3-!tc$CQ1fO2O1S1l!t|+f2!tk/O3S1mO3S1nO3S1oO3S1pO4S1q!yB%U=S1r!yz&!u39!u92!w85!s8/@O1S1s!uY3!s$7S1t!u$'l!vi/uO4S1v!t\H?!s>:!s/%W!t4%wO1S1xO1S1y!t]Az!wL+W2S1{!xb%Q!|J6?!ux4!s8+b!sw/|!s1,}!t;02!x4,!t5;8Q!sZ1S1~O!xE320O4S2!x#1~!t#F!|,2!s85:!t|0!s$9!u:F!vC8!v^59!t<F1!us52O4S23!y>?!zq8!u^/wO1S24!tGAS25Q!zR$26!t:B!uM2!tF/x!t2C7!vj@?!t7C!s/%!},$S28!t;A!x$2!#4w029O3S2:O4S2;!}9E?!ti1!s;%!|tA2<!tJ+f1!tI1=O4S2>!w'E!s82!s+%c!tDA?Q29O4S2@!yFH!y=2!s5$!y>'S2A!t5=B!x52g00XZS2C!z|1S2DO4S2E!tZ/2Cg00ZIS2FO4S2G!#5UJ!tl+AO1S2HO1S2I!ti9J!yxC!yc/8Q!sm/S2K!sr-!uA2LO4S2M!t~>!sc/S2N!{OI!uQ/HO1!s$8!tW2OO4S2P!#:s$\=S2Qf8g00^6S2Rf^O1O2!sA%_fS2S!#;61g00a_S2T!x+5cTS2U!t83VO4S2W!x+0U!{<,0!sS1XO4S2Y!tJ%eKS2Z!sX$O2S2[!sh$GQ1>fV!wZC!s5%!#B:7O2S2\O3S2]!sv,P!#B4%_O2O!#5y$Fg00g2S2^Q1ff6O2Q2^f6!yq7!s%D<!tS7S2_!s73`O2O2S2a!tJ&NS2bf7g00gjS2cQ2cQ1S!tN-X!s]'dO2g00hGS2e!sg%fQ1FQ2bg00j;S2gf7O2S2h!s|%kdS2if]f7!sv%!sB%j!ui%2if]Q1VQ2_O1S2k!ubL|!uT5!uK,l!#Hi&mJS2mg00mkS2n!#KV$O2S2oQ2oQ2if^g00nKS2p!sA%f0O3S2qQ2cg00nhS2r!s>,Q2qO2S2sO3i202ivpB0120g00oES2t!t>&115S2uf]O1Q2^Q1Sg012c!uI'9O1O1!ua$8!x}%vO2S2wO2!s$ai215guard!t`$1O2i223dso!s5$!sF$33tm1!s5$3O2i243sec!s5$4O2i253thr!s5$5O2i263cdt!s5$6O2i271!s3%7O2i282l!s}%8O2i291m!s3$9O2i2:2f!sz%:O2i2;1F!s3$;O2i2<2t6!s4$<O2i2=2t5!s4$=O2i2>2t4!s4$>O2i2?2t3!s4$?O2i2@3s1!u,%@O2i2A3s10!s5$AO2i2B2s9!s4$BO2i2C2s8!s4$CO2i2D2s7!s4$DO2i2E2s!tN%EO2i2F2s!tN%FO2i2G2s!tN%GO2i2H2s!tN%HO2i2I2s2!s4$IO2i2J2a!sz%JO2i2K2a!sz%KO2i2L2a!sz%LO2i2M2a!sz%MO2i2N2a!sz%NO2i2O2a!sz%OO2i2P2a!uW%PO2i2Q2a!uV%QO2i2R2s!sB%RO2i2S2s!sB%SO2i2T2t!sl%TO2i2U2t!sP%UO2i2V2t!sP%VO2i2W2tp!s4$WO2i2X2g!s4%XO2i2Y2s!s4%YO2i2Z2ra!s4$Zg013@S2xQ14f4g0152S2yg016`S2zg018FS2{O1g01::S2|Q2{O1f6O3f5f2f3O6f0!#WJU!s/~!s/~!s/P!#YW'!#YJ'!#Y#n!#9L&3f^Q!#WA%Q!#W<'Q1T!s+$!#TR$!#R_$q!s+$!#Pb+vQ1FQ!#Km$!#H~$!#Gp$!#E7$!#Cw$!#Bv$!#AH$!#A3$!#?9$2P!s+$Qf8Q2Rf`!#=\%Q!#=W+!#<u$2Y!s+$[!s+$!#;M5a!#;M&2!tv$!#9I%h!s+$if_f7Q!#9',_Q2kQ!#87%Q2mQ!#7z'`Q2qQ2sO!}+%0Q!#7C%Q2uf_O1Q!#6od!s~$1!s-&!s6'3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!s-&A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&YO2!|PU!s/~!s/~!s/N!#3%~!#3%-_Q1HQ1IfZ!#dnbQ1Kf9Q1Lf8Q1MQ!#dH$!#4&~!#4&Ba!#4&Zb!#4&?`!#4&0`!#4&:a!#4&<`!#4&~!#4&~!#4&~!#4&~!#4&=Q!#@k$8Q2yQ2zQ2{O1Q!#@W&:O3f9f6f7!#@W~!#@W~!#@W{!#4K~!#4K-a!#4K%\!#4K~!#4K~!#4K:c!#4KZd!#4K?b!#4K0b!#4K:c!#4K<b!#4K~!#4K~!#4K~!#4K~!#4K7!}IU!s/~!s/~!s/E!#3q~!#3q-b!#3q%]fY!#3q~!#3q%!#~S&Q!#~N$YO2S2}O4Q!#4/~!#4//d!#4/Ze!#4/1b!#`Y$2cQ2}Q2dO2Q!#a=$!sC$!#4F&c!sK&}f7!se+ifc!#4M:d!#4M<c!#_6$2}Q2vO2!s$c!t-$!#4U~!#4U~!#4U~!#4UG!#Ar%<!#Ar6>O3f=f:f;!#Ar~!#Ar~!#Arr!#4v~!#4v-d!#4v%_f[!#4v~!#4v8[O2S2~!#4v~!#4v2f!#4vZg!#4v<~!#4v;e!sK&~!#4v/e!#4v:f!#4v<e!#4v%~!#4v~!#4v~!#4v~!#4v~!#4v/!}}U!s/~!s/~!s/<!#4D~!#4D-e!#4D%`f\fX!#4D~!#4D6\O2S30!#4D~!#4D2g!#4DZh!#4D;30!#4D;f!sK%30!#4D/f!#4D:g!#4D<f!#4D$30!#4D~!#4D~!#4D~!#4D~!#4D,!#B4%@!#B46BO3fAf>f?!#B4~!#B4~!#B4i!#4e~!#4e-g!#4e%bf^fZ!#4e~!#4e6^O2S31!#4e~!#4e2i!#4eZj!#4e<1!#4e;h!#4e%1!#4e/h!#4e:i!#4e<h!#4e%1!#4e~!#4e~!#4e~!#4e~12V!#A{~!#A{~!#A{d!#43~!#43-h!#43%c!#O:%!#43~!#433_O2S32!#43~!#432j!#43F!#4,$WQ2\!u7&!#4=/k!#4=<2!#4=;i!#4=%2!#4=/i!#4=:j!#4=<i!#4=%2!#4=~!#4=~!#4=~!#4=~12V!#At%D!#At6FO3fEfBfC!#At~!#At~!#At`!#4^~!#4^-j!#4^%efaf]fY!#4^~!#4^4aO2S33!#4^~!#4^2l!#4^LY!#4^9m!#4^<3!#4^;k!#4^%3!#4^/k!#4^:l!#4^<k!#4^%3!#4^~!#4^~!#4^~!#4^{!}wU!s/~!s/~!s/&!#4+~!#4+-k!#4+%f!#Ns'!#4+~!#4+1bO2S34!#4+~!#4+2m!#4+LZ!#4+9n!#4+<4!#4+;l!#4+%4!#4+/l!#4+:m!#4+<l!#4+%4!#4+~!#4+~!#4+~!#4+y!#A\%H!#A\6JO3fIfFfG!#A\~!#A\~!#A\W!#4M~!#4M-m!#4M%hfd!#j'%!#4M~!#4M1dO2S35!#4M~!#4M2o!#4ML\!#4M9p!#4M<5!#4M;n!#4M%5!#4M/n!#4M:o!#4M<n!#4M%5!#4M~!#4M~!#4M~!#4Ms!}oU!s/~!s/|!#3s~!#3s-n!#3s%i!#NJ,!#3s~!#3s/eO2S36!#3s~!#3s2p!#3sL]!#3s9q!#3s<6!#3s;o!#3s%6!#3s/o!#3s:p!#3s<o!#3s%6!#3s~!#3s~!#3s~!#3sq!#A:%L!#A:6NO3fMfJfK!#A:~!#A:~!#A:N!#4<~!#4<-p!#4<%kfg!#iB'!#4<~!#4</gO2S37!#4<~!#4<2r!#4<L_!#4<9s!#4<<7!#4<;q!#4<%7!#4</q!#4<:r!#4<<q!#4<%7!#4<~!#4<~!#4<~!#4<k!}gU!s/~!s/s!#3b~!#3b-q!#3b%l!#Mo/!#3b~!#3b,hO2S38!#3b~!#3b2s!#3bL`!#3b9t!#3b<8!#3b;r!#3b%8!#3b/r!#3b:s!#3b<r!#3b%8!#3b~!#3b~!#3b~!#3bi!#@p%P!#@p6RO3fQfNfO!#@p~!#@p~!#@pE!#4'~!#4'-s!#4'%nfj!#hE,!#4'~!#4',jO2S39!#4'~!#4'2u!#4'Lb!#4'9v!#4'<9!#4';t!#4'%9!#4'/t!#4':u!#4'<t!#4'%9!#4'~!#4'~!#4'~!#4'c!}_U!s/~!s/j!#3Q~!#3Q-t!#3Q%o!#M<1!#3Q~!#3Q'kO2S3:!#3Q~!#3Q2v!#3QLc!#3Q9w!#3Q<:!#3Q;u!#3Q%:!#3Q/u!#3Q:v!#3Q<u!#3Q%:!#3Q~!#3Q~!#3Q~!#3Qa!#@N%T!#@N6VO3fUfRfS!#@N~!#@N~!#@N<!#3r~!#3r-v!#3r%qfm!#gH/!#3r~!#3r'mO2S3;!#3r~!#3r2x!#3rLe!#3r9y!#3r<;!#3r;w!#3r%;!#3r/w!#3r:x!#3r<w!#3r%;!#3r~!#3r~!#3r~!#3r[!}WU!s/~!s/a!#3@~!#3@-w!#3@%r!#La3!#3@~!#3@%nO2S3<!#3@~!#3@2y!#3@Lf!#3@9z!#3@<<!#3@;x!#3@%<!#3@/x!#3@:y!#3@<x!#3@%<!#3@~!#3@~!#3@~!#3@Y!#@+%X!#@+6ZO3fYfVfW!#@+~!#@+~!#@+3!#3a~!#3a-y!#3a%tfp!#fK1!#3a~!#3a%pO2S3=!#3a~!#3a2{!#3aLh!#3a9|!#3a<=!#3a;z!#3a%=!#3a/z!#3a:{!#3a<z!#3a%=!#3a~!#3a~!#3a~!#3aS!}OU!s/~!s/X!#3/~!#3/-z!#3/%u!#L-5!#3/~R!$2E%S3>!#3/~!#3/2|!#3/Li!#3/1Q!#3/%}!#3/<>!#3/;{!#3/%>!#3//{!#3/:|!#3/<{!#3/%>!#3/~!#3/~!#3/~!#3/Q!#?b%\!#?b6^O3f]fZf[!#?b~!#?b~!#?b&!#3P~!#3P-|!#3P%wfs!#eN3!#3P~R!$1Y%S3?!#3P~!#3P2~!#3PLk!#3P1S!#3P$p+01@!#3S<?!#3S;}!#3S%?!#3S/}!#3S:~!#3S<}!#3S%?!#3S~!#3S~!#3S~!#3SK!}JU!s/~!s/O!~y~!~y0}!~y&x!#KV7!~y~!$0p%S3@!~y~!~y3!~6%!~|Ll!~|2T!~|,A!~|=@!~|<~!~|&@!~|0~!~|:!t{$!#3#<~!#3#%@!#3#~!#3#~!#3#~!#3#I!#?L%`!#?L6bO3faf^f_!#?L~!#?L}!#3H~!#3H,!zd%!#3K$zfv!#d`5!#3K~!$08$S3A!#3K~!#3K5B!#3KLn!#3K1V!#3K+C!#3K<A!#3K:p+01A!#3N%A!#3N-!s?$!#3Q=B!#3Q;!#4~$!#3T$A!#3T~!#3T~!#3T~!#3TC!}TU!s/~!s/F!~z~!~z3A!~z&{!#KD9!~z~=fwO2S3B!~z~!~z7C!~zMo!~z2W!~z,D!~z=B!~z?B!~z&B!~z3B!~z>C!~z@B!~z&B!~z~!~z~!~z~!~zE!#?H%d!#?H6fO3fefbfc!#?H~!#?Ht!#3C~!#3C1C!#3C%}fy!#d57!#3C~fyO2S3C!#3C~!#3C5E!#3CLq!#3C1Y!#3C+F!#3C<C!#3C>D!#3C%C!#3C2D!#3C=E!#3C?D!#3C%C!#3C~!#3C~!#3C~!#3C;!}LU!s/~!s/=!~i~!~i3D!~i&~!#K+;!~i~zO2S3D!~i~!~i7F!~iMr!~i2Z!~i,G!~i=D!~i?E!~i&D!~i3E!~i>F!~i@E!~i&D!~i~!~i~!~i~!~i=!#>~%h!#>~6jO3fifffg!#>~~!#>~k!#32~!#321F!#32$p+01Af|!#cb9!#35}|O2S3E!#35~!#355H!#35Lt!#351\!#35+I!#35<E!#35>G!#35%E!#352G!#35=H!#35?G!#35%E!#35~!#35~!#35~!#353!}GU!s/~!s/4!~[~!~[3G!~[,B!#JW=!~[|}O2S3F!~[~!~[7I!~[Mu!~[2]!~[,J!~[=F!~[?H!~[&F!~[3H!~[>I!~[@H!~[&F!~[~!~[~!~[~!~[5!#>b%l!#>b6nO3fmfjfk!#>b~!#>bb!~|~!~|3I!~|,Dp+01@!#bw;!#3#z!tD$O2S3G!#3&~!#3&5K!#3&Lw!#3&1_!#3&+L!#3&<G!#3&>J!#3&%G!#3&2J!#3&=K!#3&?J!#3&%G!#3&~!#3&~!#3&~!#3&'!}EU!s/~!s/'!~P~!~P3J!~P,Ep!#J0A!~P}AO2S3H!~P~!~P7L!~PMx!~P2`!~P,M!~P=H!~P?K!~P&H!~P3K!~P>L!~P@K!~P&H!~P~!~P~!~P~!~P,!#>L%p!#>L6rO3fqfnfo!#>L~!#>LY!~q~!~q3L!~q,Gp+01C!#b4=!~q}CO2S3I!~q~!~q7N!~qMz!~q2b!~q,O!~q=I!~q?M!~q&I!~q3M!~q>N!~q@M!~q&I!~q~!~q~!~q~2J!#>;~!#>;T!~?~!~?3M!~?,Hp!#IaF!~B{DO2S3J!~B~!~B7O!~BM{!~B2c!~B,P!~B=J!~B?N!~B&J!~B3N!~B>O!~B@N!~B&J!~B~!~B~!~B~2J!#>,%t!#>,6vO3fufrfs!#>,~!#>,P!~c~!~c3O!~c,Jp+01Fp!#aIA!~c{FO2S3K!~c~!~c7Q!~cM}!~c2e!~c,R!~c=K!~c?P!~c&K!~c3P!~c>Q!~c@P!~c&K!~c~!~c~!~cz!}8U!s/t!~1~!~13P!~1,Kp!#I4H!~1yGO2S3L!~1~!~17R!~1M~!~12f!~1,S!~1=L!~1?Q!~1&L!~13Q!~1>R!~1@Q!~1&L!~1~!~1~!~1x!#=f%x!#=f6zO3fyfvfw!#=f~!#=fG!~R~!~R3R!~R,Mp+0!#`XI!~UyIO2S3M!~U~!~U7T!~UL!v3$!~X2h!~X,U!~X=M!~X?S!~X&M!~X3S!~X>T!~X@S!~X&M!~X~!~X~!~Xr!}6U!}~~!}~{S!}~,Np!#HbM!}~wJO2S3N!}~~!}~7U!}~PB!}~2i!}~,V!}~=N!}~?T!}~&N!}~3T!}~>U!}~@T!}~&N!}~~!}~~!}~p!#=P%|!#=P6~O3f}fzf{!#=P~!#=P>!~G~!~G3U!~G,Pp+01Lp!#_mK!~JwLO2S3O!~J~!~J7W!~JPD!~J2k!~J,X!~J=O!~J?V!~J&O!~J3V!~J>W!~J@V!~J&O!~J~!~J~!~Jj!}1U!}p~!}prV!}p,Qp!#H>R!}puMO2S3P!}p~!}p7X!}pPE!}p2l!}p,Y!}p=P!}p?W!}p&P!}p3W!}p>X!}p@W!}p&P!}p~!}p~!}ph!#=4$!{,$!#=75p+01CO!{k$Bf~p+01@!#=@~!#=@5!~E~!~E3X!~E,Sp+01Op!#_6M!~EuOO2S3Q!~E~!~E7Z!~EPG!~E2n!~E,[!~E=Q!~E?Y!~E&Q!~E3Y!~E>Z!~E@Y!~E&Q!~E~!~E~!~Eb!}%U!}_~!}_iY!}_,Tp!#GuW!}bsPO2S3R!}b~!}b7[!}bPH!}b2o!}b,\!}b=R!}b?Z!}b&R!}b3Z!}b>[!}b@Z!}b&R!}b~!}b~!}b`!#<y+E!#<y9G!#<y$Fp+01C!{Q$!#<|~!#<|+!~:~!~:3[!~:,Vp+01!$<L$p!#^WM!~:sRO2S3S!~:~!~:7]!~:PJ!~:2q!~:,^!~:=S!~:?\!~:&S!~:3\!~:>]!~:@\!~:&S!~:~!~:~!~:Z!||U!}Q~!}Q`\!}Q,Wp!#GKY!}QqSO2S3T!}Q~!}Q7^!}QPK!}Q2r!}Q,_!}Q=T!}Q?!+xR%3T!}Q3]!}Q>^!}Q@!+vk%3T!}Q~!}Q~!}QX!#<]+I!#<]9K!#<]$J!{D+H!#<]~!~%~!~%4^!~%,Yp+01Up!#]rW!~+qUO2S3U!~+~!~+7`!~+PM!~+2t!~+,a!~+=U!~+?_!~+&U!~+3_!~+>`!~+@_!~+&U!~+~!~+~!~+R!|wU!}C~!}CW_!}C,Zp!#Fv^!}CoVO2S3V!}C~!}C7a!}CPN!}C2u!}C,b!}C=V!}C?`!}C&V!}C3`!}C>a!}C@`!}C&V!}C~!}C~!}CP!#<A+M!#<A9O!#<A$!{?$Kp+01L!#<Av!}s~!}s3a!}s,\p+01Xp!#]+\!}voXO2S3W!}v~!}v7c!}vPP!}v2w!}v,d!}v=W!}v?!sN&3W!}v3b!}v>c!}v@b!}v&W!}v~!}v~!}vJ!|rU!}5~!}5Nb!}5,]p!#FLc!}5mYO2S3X!}5~!}57d!}5PQ!}52x!}5,e!}5=X!}5?!+h|%3X!}53c!}5>d!}5@!+i,%3X!}5~!}5~!}5H!#;}+Q!#;}9S!#;}$!xT$Op+01P!#;}m!}e~!}e3d!}e,_p+01[p!#\;^!}em[O2S3Y!}e~!}e7f!}ePS!}e2z!}e,!+eh<3Y!}e?!+ek%3Y!}e3e!}e>f!}e@!+et%3Y!}e~!}e~!}eB!|jU!||~!||Ee!||,`p!#Ewh!}#k\O2S3Z!}#~!}#7g!}#PT!}#2{!}#,!+bK=Z!}#?!+bN&Z!}#3f!}#>g!}#@!+bW&Z!}#~!}#~!}#@!#;^+U!#;^9W!#;^$Vp!#98&T!#;^d!}W~!}W3g!}W,bp+01^p!#[Jc!}Wk^O2S3[!}W~!}W7i!}WPV!}W2}!}W,!+_==[!}W?!+_@&[!}W3h!}W>i!}W@!+_I&[!}W~!}W~!}W:!|eU!|n~!|n<h!|n,cp!#EJj!|ni_O2S3\!|n~!|n7j!|nP!+[k2~!|n,!+[n=\!|n?!+[q&\!|n3i!|n>j!|n@!+[z&\!|n~!|n~!|n8!#;?+Y!#;?9[!#;?$Zp!{2'X!#;?[!}F~!}F3j!}F,ep+01ap!#ZVh!}IiaO2S3]!}I~!}I7l!}IP!+XV1!v:$!}L,!+X\=]!}L?!+X_&]!}L3k!}L>l!}L@!+Xh&]!}L~!}L~!}L2!|c~!|cek!|c,fp!#Dxo!|cgbO2S3^!|c~!|c7m!|cPZ!|c5B!|c,!+U;=^!|c?!+U>&^!|c3l!|c>m!|c@!+UG&^!|c~!|c~!|c0!#;%+]!#;%9_!#;%$!{0$[p+01\!#;%R!};~!};3m!};,hp+01dp!#Ykm!}>gdO2S3_!}>~!}>7o!}>P\!}>5D!}>+20!}>=_!}>?!+R/&_!}>3n!}>>o!}>@!+R8&_!}>~!}>~!}>&!|U~!|U\n!|U,!wN$!#DTq!|UeeO2S3`!|U~!|U620!|UP]!|U5E!|U,1!|U=`!|U?!+Ni&`!|U3o!|U=20!|U@!+Nr&`!|U~!|U~!|U$!#:e+a!#:e9c!#:e$bp!#V~&`!#:eI!},~!},220!},,kp+01gp!#Y$o!},egO2S3a!},~!},72!},P_!},5G!},,3!},=a!},>21!},&a!},221!},>2!},?21!},&a!},~!},}!|D~!|DS1!|D,lp!#D#y!|GchO2S3b!|G~!|G73!|GP`!|G5H!|G,4!|G=b!|G?2!|G&b!|G32!|G>3!|G@2!|G&b!|G~!|G{!#:F+e!#:F9g!#:F$fp!#8I&d!#:F@!|w~!|w33!|w,np+01jp!#X:t!|wcjO2S3c!|w~!|w75!|wPb!|w5J!|w,6!|w=c!|w?4!|w&c!|w34!|w>5!|w@4!|w&c!|w~!|wu!|6~!|6J4!|6,op!#CR{!|6akO2S3d!|6~!|676!|6Pc!|65K!|6,7!|6=d!|6?5!|6&d!|635!|6>6!|6@5!|6&d!|6~!|6s!#:#+i!#:#9k!#:#$j!z{+h!#:#7!|f~!|f36!|f+2!tp$mp!#WFy!|iamO2S3e!|i~!|i78!|iPe!|i5M!|i,9!|i=e!|i?7!|i&e!|i37!|i>8!|i@7!|i&e!|i~!|im!|$~!|$A7!|$,2p!#B}~=!|$`nO2S3f!|$~!|$79!|$Pf!|$5N!|$,:!|$=f!|$?8!|$&f!|$38!|$>9!|$@8!|$&f!|$~!|$k!#9c+m!#9c9o!#9c$!zv$kp+01l!#9c-!|X~!|X39!|X,4p+020p!#VU~!|[^20O2S3g!|[~!|[7;!|[Ph!|[5P!|[,<!|[=g!|[?:!|[&g!|[3:!|[>;!|[@:!|[&g!|[~!|[e!{r~!{r8:!{r,5p!#BS~!#BS$!{r^1O2S3h!{r~!{r7<!{rPi!{r5Q!{r,=!{r=h!{r?;!{r&h!{r3;!{r><!{r@;!{r&h!{r~!{rc!#9G'21!#9G823O!{%$2p!#T3%20!#9G$!|J~!|J0<!|J,7!t^$p!#Ud~>!|J^3O2S3i!|J~!|J7>!|JPk!|J5!+2$+2?!|J=i!|J?=!|J&i!|J3=!|J>>!|J@=!|J&i!|J~!|J]!{a~!{a/=!{a,8p!#A~~!#A~'OOf;!{dZ4O2S3j!{d~!{d7?!{dPl!{d5!+-h+2!+:f=j!{d?>!{d&j!{d3>!{d>?!{d@>!{d&j!{d~!{d[!#9$+5!#9$97!#9$$6p!#7T%24!#9$$!|<~!vq%!|<+:!tN+!#Ts~AOOf=!|<Z6O2S3k!|<~!|<7A!|<Pn!|<5!+'Y+2B!|<=k!|<?@!|<&k!|<3@!|<>A!|<@@!|<&k!|<~!|<U!{S~!vL$!{S+;p!#AQ~!#AQ'OOf>Q1Kf:!{SU7O2S3l!{S~!{S7B!{SPo!{S5!+$2+2!+4-=l!{S?!+4-&l!{S3!+4-=2!+4-?2!+4-&l!{S~!{SS!#8a+9!#8a9;!#8a$:!zi+8!#8a$!|'yB!|',!#kM$p!#T#~!#T#%OOf@Q1Kf<!|-U9O2S3m!|-~!|-7D!|-O21!|-5!'|u+2E!|-=m!|-?C!|-&m!|-3C!|->D!|-@C!|-&m!|-~!|-M!{ExC!{E,!wb$!#@|~!#@|'OOfAQ1Kf=Q1Lf9!{E69!{E/9!{E/:O2S3n!{E&U!sE$Q1[Q1`!s92eQ1h!s92jQ1p!s9&r!t0+!sC'tQ1u!sV2zQ20!s92~Q22!s91!/|C%!s907Q2:!s92<Q2=!s92!/wp$!s90BQ2D!s92CQ2F!s92JQ2L!s92NQ2!&UC%2Qf9!}K&!+/<-!ue22TQ2V!sj2UQ2!%M%%!/r9$9!sc%!}l+2!}l5!'{x+2!+/c=n!}l?!+/c&n!}l3!+/c=2!+/c?2!+/c&n!}l~!}lK!#:l+=!#:l9?!#:l$!w%$;p+02<!#:l$!~DpE!~D,@!t2$p!#U]~!#U]+OOfCQ1Kf?Q1Lf;!~G6;!~G/;!~G/<O2S3o!zb/;!~G5;!~G5;!~G2;!{`/;!~G5;!~G5;!~G5;!~G5;!~G5;!~G5;!~G5;!~G5;!~G5;!~G5;!~G2;!~G&G!~G-!ue2!~G4;!~G5;!~G24!~G5!'{2+2H!~G=o!~G?F!~G&o!~G3F!~G>G!~G@F!~G&o!~G~!~GE!}^o!+&b+2Ap!#EH~!#EH1OOfDQ1Kf@Q1Lf<!}^6<!}^/<f8!}^,=O2S3p!yy/<!}^5<!}^5<!}^2<!zw/<!}^5<!}^5<!}^5<!}^5<!}^5<!}^5<!}^5<!}^5<!}^5<!}^5<!}^2<!}^&!+,C-!ue2!}^4<!}^5<!}^25!}^5!'z5+2!+,j48!}^'p!}^4bQ2gf8!s3&!}0%!sU%3pf8!}e1!+,q=2!+,q?2!+,q&p!}e~!}eC!#<~+!&^O92!&^O$2Bp+02?p+02@!#<~-!~=aH!~=,C!t-+!#Yi~!#Yi%OOfFQ1KfBQ1Lf>!~=6>!~=/>f:!~=,?O2S3q!zX/>!~=5>!~=5>!~=2>!{V/>!~=5>!~=5>!~=5>!~=5>!~=5>!~=5>!~=5>!~=5>!~=5>!~=5>!~=2>!~=&J!~=-!ue2!~=4>!~=5>!~=27!~=5!'yH+2K!~=4:!~='q!~=9:!~=/I!sU%3qf:!~=1I!~=>J!~=@I!~=&q!~=~!~==!}Tf!+$t+2Dp!#GP~!#GP4OOfGQ1KfCQ1Lf?!}W6?!}W/?f;!}W,@O2S3r!yr/?!}W$!0XQ%!yH%f7!0PE1!sU1!}s3?!}s2?!{4/?!}s5?!}s5?!}s5?!}s5?!}s5?!}s5?!}s5?!}s5?!}s5?!}s5?!}s2?!}s&!+'n-!ue2!}s4?!}s5?!}s28!}s5!'xk+2!++='1FQ!0E_$7O2Q2^f7Q!0D\$!s?$bf;!~1'r!~19;!~1/J!sU%3rf;!~11!++Z=2!++Z?2!++Z&r!~1~!~1;!#=@+!&^n92!&^n$2Fp!#<=&!&^n%!~a^K!~a,!s}$Bp!#^V~!#^V/OOfIQ1KfEQ1LfA!~a6A!~a/Af=!~a,BO2S3s!z`/A!~a69!~a=A!~a5A!~a2A!{z/A!~a5A!~a5A!~a5A!~a5A!~a5A!~a5A!~a5A!~a5A!~a5A!~a5A!~a2A!~a&M!~a-!ue2!~a4A!~a5A!~a2:!~a5!'x[+2N!~a49!~a%9!~a1=!~a's!~a9=!~a/L!sU%3sf=!~a1L!~a>M!~a@L!~a&s!~a~!~a5!}x]!+$4+2Gp!#H6~!#H64OOfJQ1KfFQ1LfB!}x6B!}x/Bf>!}x,CO2S3t!yw/B!}x6:!}x=B!}x5BQ!0p]&Q1kf6O1Q1o!s[+r!t[+!sR'!~/3B!~/5B!~/5B!~/5B!~/5B!~/5B!~/5B!~/5B!~/5B!~/5B!~/2B!~/&N!~/-!ue2!~/4B!~/5B!~/2;!~/5!'xH+2O!~/4:!~/%:!~/1>!~/'t!~/9>!~//M!sU%3tf>!~/1!++%=2!++%?2!++%&t!~/~!~/3!#=b+!&_s92!&_s$2Jp!}n'H!#=b7!~_FN!~_,!s'$Ep!#_3~!#_32OOfLQ1KfHQ1LfD!~b6D!~b/Df@!~b,EO2S3!|X0D!~b6<!~b=D!~b5D!~b08!~b3D!{{/D!~b5D!~b5D!~b5D!~b5D!~b5D!~b5D!~b5D!~b5D!~b5D!~b5D!~b2D!~b&P!~b-!ue2!~b4D!~b5D!~b2=!~b5!'xG+2Q!~b4<!~b%<!~b1@!~b'u!~b9@!~b/O!sU%3uf@!~b1O!~b>P!~b@O!~b&u!~b~!~b,!}yT!+#j+!~o%!#HY~!#HY4OOfMQ1KfIQ1LfE!}y6E!}y/EfA!}y,FO2S3v!yi/E!}y6=!}y=E!}y5E!}y09O!1/&,5O1Q1nO3!~0-E!{I/E!~05E!~05E!~05E!~05E!~05E!~05E!~05E!~05E!~05E!~05E!~02E!~0&!+'&-!ue2!~04E!~05E!~02>!~05!'xF+2R!~04=!~0%=!~01A!~0'v!~09A!~0/P!sU%3vfA!~01!+'n=2!+'n?2!+'n&v!~0~!~0'!#=d+!&a>92!&a>$2Np+02Kp+02L!#=d-!~`FQ!~`,Lp+02Hp!#_{~!#_{5OOfOQ1KfKQ1LfG!~c6G!~c/GfC!~c,HO2S3w!zD/G!~c6?!~c=G!~c5G!~c0;!~c/7!~c5G!{|/G!~c5G!~c5G!~c5G!~c5G!~c5G!~c5G!~c5G!~c5G!~c5G!~c5G!~c2G!~c&S!~c-!ue2!~c4G!~c5G!~c2@!~c5!'xQ+2T!~c4?!~c%?!~c1C!~c'w!~c9C!~c/R!sU%3wfC!~c1R!~c>S!~c@R!~c&w!~c~O2!}zK!+#i+2Mp!#H\~!#H\:OOfPQ1KfLQ1LfH!}z6H!}z/HfD!}z,IO2S3x!y[/H!}z6@!}z=H!}z5H!}z0<!}z/8O!1E}2m!~/$!~1,H!{J/H!~15H!~15H!~15H!~15H!~15H!~15H!~15H!~15H!~15H!~15H!~12H!~1&!+'8-!ue2!~14H!~15H!~12A!~15!'x\+2U!~14@!~1%@!~11D!~1'x!~19D!~1/S!sU%3xfD!~11!+'y=2!+'y?2!+'y&x!~1~!#=f+!&c#92!&c#$!wm%Op+02!&c#>!~a-T!~a,!s]$Kp!#_}~!#_}5OOfRQ1KfNQ1LfJ!~a6J!~a/JfF!~a,KO2S3y!z3/J!~a6B!~a=J!~a5J!~a0>!~T/:!s3/6!~a7J!{z/J!~a5J!~a5J!~a5J!~a5J!~a5J!~a5J!~a5J!~a5J!~a5J!~a5J!~a2J!~a&V!~a-!ue2!~a4J!~a5J!~a2C!~a5!'xs+2W!~a4B!~a%B!~a1F!~a'y!~a9F!~a/U!sU%3yfF!~a1U!~a>V!~a@U!~a&y!~ax!}xB!+#}+2Pp!#H\~!#H\=OOfSQ1KfOQ1LfK!}{6K!}{/KfG!}{,LO2S3z!yM/K!}{6C!}{=K!}{5K!}{0?!}n/!#Hg4!s3%!1\@,3!t803!~B2K!{[/K!~B5K!~B5K!~B5K!~B5K!~B5K!~B5K!~B5K!~B5K!~B5K!~B5K!~B2K!~B&!+'k-!ue2!~B4K!~B5K!~B2D!~B5!'yE+2X!~B4C!~B%C!~B1G!~B'z!~B9G!~B/V!sU%3zfG!~B1!++T=2!++T?2!++T&z!~Bv!#=u+!&e>92!&e>$2Vp+02Sp+02!&e>5!~r-W!~r,!#pu$p!#`7~!#`78OOfUQ1KfQQ1LfM!~r6M!~r/MfI!~r,NO2S3{!y}/M!~r6E!~r=M!~r5M!~r0A!~e/=!s3/9!~r85!~r@M!|3/M!~r5M!~r5M!~r5M!~r5M!~r5M!~r5M!~r5M!~r5M!~r5M!~r5M!~r2M!~r&Y!~r-!ue2!~r4M!~r5M!~r2F!~r5!'yr+2Z!~r4E!~r%E!~r1I!~r'{!~r9I!~r/X!sU%3{fI!~r1X!~r>Y!~r@X!~r&{!~rp!~19!+$k+!~_%!#H|~!#H|:OOfVQ1KfRQ1LfN!~16N!~1/NfJ!~1,OO2S3|!y</N!~16F!~1=N!~15N!~10B!}|/!#I/:!~1-6!~1@N!{J/N!~15N!~15N!~15N!~15N!~15NQ!1gP-!ux>!~E4N!~E5N!~E5N!~E5N!~E2N!~E&!++m-!uy2!~E4N!~E5N!~E2G!~E5!'zU+2[!~E4F!~E%F!~E1J!~E'|!~E9J!~E/Y!sU%3|fJ!~E1!+,V=2!+,V?2!+,V&|!~En!#>1+!&h092!&h0$2Zp+02Wp+02!&h0+!~u-Z!~u,Up+02Qp!#`[~!#`[;OOfXQ1KfTQ1LfP!~x6P!~x/PfL!~x,QO2S3}!yo/P!~x6H!~x=P!~x5P!~x0D!~k/@!s3/<!~x88!~x@P!{}/P!~x5P!~x5P!~x5P!~x5P!~x5P!~x04!tf/S3~!sP2!~{3P!~{5P!~{5P!~{5P!~{2P!~{&\!~{-!u|2!~{4P!~{5P!~{2I!~{421!~{,]!~{4H!~{%H!~{1L!~{'}!~{9L!~{/[!sU%3}fL!~{1[!~{>\!~{@[!~{&!10eh!v+'!~:$!+&%+!#Io$!#IA~!#IA=OOfYQ1KfUQ1LfQ!~:6Q!~:/QfM!~:,RO2S4!{q0Q!~:6I!~:=Q!~:5Q!~:0E!~,/!#IL:!~:-9!~:@Q!{</Q!~:5Q!~:5Q!~:5Q!~:5Q!~:5Q!~:0!#K#/S41!sP2!~:3Q!~:5Q!~:5Q!~:5Q!~:2Q!~:&]!~:-!u|2!~:4Q!~:$!#KI%!~:%Q!~:2J!~:52!~:,^!~:4I!~:%I!~:1M!~:&40!~:9M!~:/\!sU%40fM!~:1!+-o=2!+-o?2!+-o%4!0xcf!#>/+!&k692!&k6$2^p+02[!tM%6f0!~m,]!~m,Xp+02Tp!#a%~!#a%>OOf[Q1KfWQ1LfS!~p/g01;`Q1!&D_+2Yp!#@%~!#@%COOf\Q1KfXQ1LfT!ty,!tr$FQ1PfU!#4l-UfQ!#4l+VO2S4!~80U!#4l5M!#4l<U!#4l4U!#4l/I!#4_-!#4y:!#4l,=!#4l?U!}n/U!#4l4U!#4l4U!#4l4U!#4l4U!#4l4U!#4l/!#6T/S4!u{2!#4l3U!#4l4U!#4l4U!#4l4U!#4l1U!#4l%!'s~-!u|2!#4l3UQ2UQ!#6_&!#4l$U!#4l1N!#4l46!#4l+b!#4l3M!#4l$M!#4l0Q!#4l&2!#4l8Q!#4l-`!sU%42fQ!#4l0!'tg=2!'tg?2!'tg%4!0kSdS44!#4o-!&e@92cO3S4!}y$bp+02_f1O6!2QM$i2[2ms!tt$!%I^$PfT!},/TfP!},,UO2S46!wy/T!},6L!},=T!},5T!},0H!|x/!#J<:!},-<!},@T!z//T!},5T!},5T!},5T!},5T!},5T!},0!#Ko/S47!sP2!},3T!},5T!},5T!},5T!},2T!},&!+0J-!u|2!},4TQ2UQ!#Kz&!},%T!},2M!},55!},,a!},4L!},%L!},1P!},'6!},9P!},/_!sU%46fP!},1!+13=2!+13?2!+13%4!0@Xf!ue$!#:A$4!$Bs,aQ!|u/!#<Z+[p!#V&&!#aY~!#aY;OOf^Q1KfZQ1LfV!#>U,6f0Q1PfW!~Q/XfT!~Q,YO2S48!yE/X!~Q6P!~Q=X!~Q5X!~Q0L!~D/!~^;!~Q-@!~Q@X!{S/X!~Q5X!~Q5X!~Q5X!~Q5X!~Q5X!~Q0!#49/S49!sP2!~Q3X!~Q5X!~Q5X!~Q5X!~Q2X!~Q&!'tQ-!u|2!~Q4XQ2UQ!#4D&!~Q%X!~Q2Q!~Q59!~Q,e!~Q4P!~Q%P!~Q1T!~Q'8!~Q9T!~Q/c!sU%48fT!~Q1!'u:=2!'u:?2!'u:%4!021d!uc$!|-$YfU!|-,ZO2S4!y+0Y!|-6Q!|-=Y!|-5Y!|-0M!{y/!#Em:!|--A!|-@Y!y0/Y!|-5Y!|-5Y!|-5Y!|-5Y!|-5Y!|-0!#GH/S4;!sP2!|-3Y!|-5Y!|-5Y!|-5Y!|-2Y!|-&e!|--!u|2!|-4Y!|-$!vT&!|-%Y!|-2R!|-5:!|-,f!|-4Q!|-%Q!|-1U!|-':!|-9U!|-/d!sU%4:fU!|-1d!|->e!|-@d!|-&!/yab!#;H+!&pS92!&pS$2f!~-%!#;_'_p!#;d~!#;dFOOfbQ1Kf^Q1LfZ!#;b2!~P$[fW!~P,\O!{q0\!~M6T!~M=\!~M5\!~M0P!~@/!#;b:!~M-D!~M@\!{O/\!~M5\!~M5\!~M5\!~M5\!~M5\!~M0!#==/S4<!sP2!~M3\!~M5\!~M5\!~M5\!~M2\!~M&h!~M-!u|2!~M4\!~M$!t^&!~M%\!~M2U!~M5=!~M,i!~M4T!~M%T!~M1X!~M&!yc+]O2S4=!~Z9X!~Z/g!sb%4=fX!~Z1g!~Z>h!~Z@g!~Z&!/_Lb!vf,]!{r6U!{r=]!{r5]!{r0Q!{e/!#;N:!{r-E!{r@]!xt/]!{r5]!{r5]!{r5]!{r5]!{r5]!{r0!#=%/S4>!sP2!{r3]!{r5]!{r5]!{r5]!{r2]!{r&!'r[-!u|2!{r4]!{r$;!{r/]!{r2V!{r5>!{r,j!{r4U!{r%U!{r1Y!{r3^O2S4?!{r9Y!{r/h!sb%4?fY!{r1!'sQ=2!'sQ?2!'sQ%4!/Ob`!#;L+!&qx92!&qx$2j!}p%!#;L'cp!#;Q~!#;QIOOffQ1KfbQ1Lf^!#;O2!y3$_!~?6W!~?=`!~?5`!~?0T!~2/!#;@:!~?-H!~?@`!{A/`!~?5`!~?5`!~?5`!~?5`!~?5`!~?0!#<s/S4@!sP2!~?3`!~?5`!~?5`!~?5`!~?2`!~?&!'ia-!u|2!~?4`!~?$<!~?/`!~?2!'j&42!'j&+2m!~?4X!~?%X!~?1\!~?3aO2S4A!~?9\!~?/k!sb%4Af\!~?1!'jT=2!'jT?2!'jT%4!/BL`!vd,a!{A5a!{A0U!{4/!#:g:!{A-I!{A@a!xC/a!{A5a!{A5a!{A5a!{A5a!{A5a!{A0!#<B/S4B!sP2!{A3a!{A5a!{A5a!{A5a!{A2a!{A&!'h?-!u|2!{A4a!{A$>!{A/a!{A2!'h`42!'h`+2n!{A4Y!{A%Y!{A1]!{A3bO2S4C!{A9]!{A/l!sb%4Cf]!{A1!'i2=2!'i2?2!'i2%4!/2N^!#:X+!&rm92!&rm$2n!}=%!#:X'gp!#:]~!#:]LOOfjQ1KffQ1Lfb!#:[7c!}i5d!}i0X!}\/!#:9:!}i-L!}i@d!zk/d!}i5d!}i5d!}i5d!}i5d!}i5d!}i0!#;l/S4D!sP2!}i3d!}i5d!}i5d!}i5d!}i2d!}i%3!'_;-!u|2!}i4d!}i$@!}i/d!}i2!'_\42!'_\+31!}i4\!}i%\!}i1`!}i3eO2S4E!}i9`!}i/o!sb%4Ef`!}i1!'`-=3!'`-?2!'`-%4!-}?^!vb,e!{+0Y!zw/!#9|:!{+-M!{+@e!x-/e!{+5e!{+5e!{+5e!{+5e!{+5e!{+0!#;W/S4F!sP2!{+3e!{+5e!{+5e!{+5e!{+2e!{+&1!{+-!u|2!{+4e!{+$B!{+/e!{+2^!{+5F!{+,2!{+4]!{+%]!{+1a!{+3fO2S4G!{+9a!{+-30!sb%4G!2sN,!zh'!{+<1!{+?30!{+&!-md\!#9m'3!&s;93!&s;$32!|~%!#9m'kp!#9r~!#9rOOOfnQ1KfjQ1Lff!#9p7g!}W0[!}J/W!s3/S!}W8O!}W@h!zY/h!}W5h!}W5h!}W5h!}W5h!}W5h!}W0!#;E/S4H!sP2!}W3h!}W5h!}W5h!}W5h!}W2h!}W&4!}W-!u|2!}W4h!}W$D!}W/h!}W2a!}W5I!}W,5!}W4`!}W%`!}W1d!}W3iO2S4I!}W9d!}W/3!sb%4I!2cV,!s?%!}W>4!}W@3!}W&!-`x\!uh$rfi!v}/i!y{5i!y{5i!y{5i!y{5i!y{5i!y{0!#:</S4J!sP2!y{3i!y{5i!y{5i!y{5i!y{2i!y{&!'[N-!u|2!y{4i!y{$F!y{/i!y{2!'[o42!'[o+36!y{4a!y{%a!y{1e!y{3jO2S4K!y{9e!y{/4!sb%4K!2]J,!y_'!y{<!'\A?3!'\A%4!-PtZ!#8R+!&re93!&re$36!{s%!#8R'op!#8W~!#8WROOfrQ1KfnQ1Lfj!#8U2rfk!yS/l!|Q5l!|Q5l!|Q5l!|Q5l!|Q5l!|Q0P!|Q1L!sP2!|Q3l!|Q5l!|Q5l!|Q5l!|Q2l!|Q&!'Q~-l!u|1!|Q4l!|Q$H!|Q/l!|Q2!'RG42!'RG+39!|Q4!{z$^fd!|Q1h!|Q3mO2S4M!|Q9h!|Q/7!sb%4M!2K_,!s?%!|Q>!'Rq?3!'Rq%4!-CbZ!v^,m!yo5m!yo5m!yo5m!yo5m!yo5m!yo0Q!yo1N!sP2!yo3m!yo5m!yo5m!yo5m!yo2m!yo&!'Om-m!yo/m!yo5m!yo$J!yo/m!yo2!'P642!'P6+3:!yo4e!yo%e!yo1i!yo3nO2S4O!yo9i!yo/8!sb%4Ofi!yo1!'P`=3!'P`?38!yo&!-4/X!#7@+!&qD93!&qD$3:!{e%!#7@&33p!#7E~!#7EUOOfvQ1KfrQ1Lfn!#Hr7o!|H5p!|H5p!|H5p!|H5p!|H5p!|H0T!|H1P!sP2!|H3p!|H5p!|H5p!|H5p!|H2p!|H&!'Ff-p!|H/p!|H5p!|H$L!|H/p!|H2!'G/42!'G/+3=!|H4h!|H%h!|H1l!|H231O2S4Q!|H9l!|H/;!sb%4Qfl!|H1!'GY=3!'GY?3!'GY%4!-#@X!v\,q!yZ5q!yZ5q!yZ5q!yZ5q!yZ0U!yZ1R!sP2!yZ3q!yZ5q!yZ5q!yZ5q!yZ2q!yZ&=!yZ-q!yZ/q!yZ5q!yZ$N!yZ/q!yZ2j!yZ5R!yZ,>!yZ4i!yZ%i!yZ1m!yZ32O2S4S!yZ9m!yZ/<!sb%4S!29p,!y>'!yZ<=!yZ@<!yZ&!,o|V!#6z+!&mR93!&mR$3>!{N%!#6z'7p!#7#~!#7#XOOfzQ1KfvQ1Lfr!#6}7s!|65t!|65t!|65t!|65t!|60X!|61T!sP2!|63t!|65t!|65t!|65t!|62t!|6&!0L+-t!|6/t!|65t!|6$P!|6/t!|62m!|65U!|6,A!|64l!|6%l!|61p!|635O2S4U!|69p!|6/?!sb%4U!2$S,!s?%!|6>@!|6@?!|6&!,c[V!vZ,u!yE5u!yE5u!yE5u!yE0Y!yE1V!sP2!yE3u!yE5u!yE5u!yE5u!yE2u!yE&!'AQ-u!yE/u!yE5u!yE$R!yE/u!yE2!'Ar42!'Ar+3B!yE4m!yE%m!yE1q!yE36O2S4W!yE9q!yE/@!sb%4W!1y},!y%'!yE<!'BD?3!'BD%4!,TeT!#6S+!&g#93!&g#$3B!{7%!#6S';p!#6X~!#6X[OOf~Q1KfzQ1Lfv!#6V7w!{|5x!{|5x!{|5x!{|0\!{|1X!sP2!{|3x!{|5x!{|5x!{|5x!{|2x!{|&!'8r-x!{|/x!{|5x!{|$T!{|/x!{|13!'9;42!'9;+3E!{|4p!{|%p!{|1t!{|39O2S4Y!{|9t!{|/C!sb%4Y!1i%,!s?%!{|>!'9e?3!'9e%4!,HmT!vX,y!y05y!y05y!y00]!y01Z!sP2!y03y!y05y!y05y!y05y!y02y!y0&!'4W-y!y0/y!y05y!y0$V!y0/y!y02!'4W42!'4W+3F!y04q!y0%q!y01u!y03:O2S4[!y09u!y0/D!sb%4[fu!y01!'5%=3!'5%?3!'5%%4!,:ER!#6++!&_k93!&_k$3F!zx%!#6+'?p!#61~!#61[O!s2$CQ1Kf~Q1Lfz!#6/7{!{j5|!{j5|!{j0`!{j1\!sP2!{j3|!{j5|!{j5|!{j5|!{j2|!{j&!'#B-|!{j/|!{j5|!{j$!%B]/|!{j2!'#B42!'#B+3I!{j4t!{j%t!{j1x!{j3=O2S4]!{j9x!{j/G!sb%4]fx!{j1!'#e=3!'#e?3!'#e%4!,-sR!vV,}!xs5}!xs0a!xs1^!sP2!xs3}!xs5}!xs5}!xs5}!xs2}!xs&!0#w-}!xs/}!xs5}!xs$Z!xs/}!xs26!xs5^!xs,J!xs4u!xs%u!xs1y!xs3>O2S4_!xs9y!xs/H!sb%4_!1WH,!xW'!xs<!0$p?3!0$p%4!+xkP!#5]+!&Wf93!&Wf$3J!za%!#5]'Cp!#5b~!#5b[!#5]$GQ!#5l$CQ1Lf~!#5`6p+01@!{[4p!-g5$!{^-d!{^1`!sS5!{a2!s<&!{d2!s<&!{g2!s<&!{j2!s<&!{m/!s9&!{p$!/q;,!s=$!{s-!sM&!{v2!s<&UQ!#7a&!{y$!sb%!{|19!{|5a!{|,M!{|4x!{|%x!{|1|!{|3AO2S4a!{|9|!{|/K!sb%4a!1GI,!s?%!{|>!/r@?3!/r@%4!+n3P!vZ0B!y#0e!y#1b!w/2B!y#8B!y#8B!y#8B!y#8B!y#5!&g2%3M!y#1B!y#2B!y#8B!y#$^!y#2!&g>13!&rG42!&rG+3!&rG4y!y#%y!y#1}!y#3BO2S4c!y#9}!y#/L!sb%4c!1AA,!xc'!y#<!&rT?3!&rT%4!+`rN!#5{+!&O}93!&O}$3N!zk%!#5{'Gp!#6$~!#6$[!#5{$K!#5{%GQ!%Lg$C!#5~:D!{g0!4Uc/!yl2E!{d8E!{d8E!{d8E!{d8E!{d5!&Y&%3P!{d1E!{d2E!{d8E!{d$`!{d2!&Y613!&d@42!&d@+3!&d@4|!{d%|!{d0p!#6|$!{g1EO2S4d!{g8p!#7>+!{5%O!sh+4d!sC&!{p/!&dY=3!&dY?3!&dY%4!+`TN!vd0F!x\8F!x\8F!x\8F!x\8F!x\5F!x\&Q!x\1F!x\2F!x\8F!x\$b!x\2F!x\2!&^l42!&^l+3!&^l4}!x\%}!x\4B!x\3FO2S4e!x\<B!x\/P!sh+4e!sC&!x\/!&_,=3!&_,?3!&_,%4!+\GL!#5L+!&Gc93!&Gc$3!w`$!&iP+3Kp!#5Q~!#5Q[!#5L$O!#5L%K!#5L%G!#5L:H!{D8I!{D8I!{D8I!{D8I!{D5I!{D&T!{D1I!{D2I!{D8IQ!4\H-h!#7D4!{X+I!{X2!&PV42!&PV+3!&PV3p!#4H%2^!s0$!{^4E!{^3IO2S4f!{^<E!{^/S!sh+4f!sC&!{^/!&Pu=3!&Pu?3!&Pu%4!+[}L!v|0J!x^8J!x^8J!x^8J!x^5!&J3%3U!x^1J!x^2J!x^8J!x^0i!x^>!&JS13B!x^5j!x^,V!x^7B!x^+B!x^4F!x^3JO2S4g!x^<!&Jl-3T!sh+4!sC'!x^/!/PP=3!/PP?3!/PP%4!+X$J!#5<+!&?&93!&?&$3V!zF%!#5<'Op!#5A~!#5A[!#5<$S!#5<%O!#5<%K!#5<:L!{F8M!{F8M!{F8M!{F5!&;C%3X!{F1M!{F2M!{F8M!{F0l!{F>!&;c13E!{F5m!{F,Y!{F7E!{F+E!{F4I!{F3MO2S4h!{F<!&;|-3W!sh+4h!sC&!{F/!/BZ=3!/BZ?3!/BZ%4!+WTJ!vz0N!xF8N!xF8N!xF5!&5D%3Y!xF1N!xF2N!xF8N!xF0m!xF>!&5d13!&A'42!&A'+3Z!xF7F!xF+F!xF4J!xF3NO2S4i!xF<!&5}-3X!sh+4i!sC&!xF/!&AJ=3!&AJ?3!&AJ%4!+SPH!#4d+!&5]93!&5]$3Z!z+%!#4d'Sp!#4i~!#4i[!#4d$W!#4d%S!#4d%O!#4d:P!{-8Q!{-8Q!{-5!%~;%3\!{-1Q!{-2Q!{-8Q!{-0p!{->!%~[13!&1o43!&1o+3]!{-7I!{-+I!{-4M!{-3QO2S4j!{-<!%~t-3[!sh+4j!sC&!{-/!&26=3!&26?3!&26%4!+RrH!vx0R!x-8R!x-5R!x-&]!x-1R!x-2R!x-8R!x-0q!x->R!x-2!&'c43!&'c+3^!x-7J!x-+J!x-4N!x-3RO2S4k!x-<N!x-/\!sh+4k!sC&!x-/!&+&=3!&+&?3!&+&&!+NdF!#44+!&'b93!&'b$3^!yj%!#44'Wp!#49~!#49[!#44$[!#44%W!#44%S!#44:T!zn8U!zn5!%}E%3`!zn1U!zn2U!zn8U!zn0t!zn>!%}e13!%s^43!%s^+3a!zn7M!zn+M!zn4Q!zn3UO2S4l!zn<!%}~-3_!sh+4l!sC&!zn/!%s}=3!%s}?3!%s}&!+N#F!vv0V!wn5V!wn&a!wn1V!wn2V!wn8V!wn0u!wn>V!wn2!&&U43!&&U+3b!wn7N!wn+N!wn4R!wn3VO2S4m!wn<R!wn/`!sh+4m!sC&!wn/!&&t=3!&&t?3!&&t&!+IgD!#3\+!&&O93!,hi$3b!yP%!#3\'[p!#3a~!#3a[!#3\$_!#3\%[!#3\%W!#3\:X!zV5!%k'%3d!zV1Y!zV2Y!zV8Y!zV0x!zV>!%kK13!%tS43!%tS+3e!zV7Q!zV+Q!zV4U!zV3YO2S4n!zV<!%kd-3c!sh+4n!sC&!zV/!%tr=3!%tr?3!%tr&!+FQD!wV,Z!wV&e!wV1Z!wV2Z!wV8Z!wV0y!wV>Z!wV2!%o{43!%o{+3f!wV7R!wV+R!wV4V!wV3ZO2S4o!wV<V!wV/d!sh+4o!sC&!wV/!%pB=3!%pB?3!%pB&!+?`B!#3++!%oz93!%oz$3f!y6%!#3+'_p!#31~!#31[!#3+$c!#3+%_!#3+%[!#3+1!z>%!%kL%3g!z>1]!z>2]!z>8]!z>0|!z>>!%bx13!%kl43!%kl+3i!z>7U!z>+U!z>4!%c%23]O2S4p!z><!%c+-3g!sh+4p!sC&!z>/!%k~=3!%k~?3!%k~&!+<9B!w=,^!w=2^!w=8^!w=0}!w=>^!w=2!%g743!%g7+3j!w=7V!w=+V!w=4Z!w=3^O2S4q!w=<Z!w=/h!sh+4q!sC&!w=/!%gI=3!%gI?3!%gI&!+59@!~S,!%g%93!%g%$3j!xs%!~S+cp!~X~!~X]!~S%g!~S&c!~S&_!~S3!y}$`!y}2a!y}8a!y}/p!$8-&!z$:!%Z]13!%bx43!%bx+3m!z$7Y!z$+Y!z$4!%Zf23aO2S4r!z$<!%Zi-3k!sh+4r!sC&!z$/!%c2=3!%c2?3!%c2&!+10@!vs0b!w18b!w13B!w1>b!w12!%^h43!%^h+3n!w17Z!w1+Z!w14^!w13bO2S4s!w1<^!w1/l!sh+4s!sC&!w1/!%^z=3!%^z?3!%^z&!+%X>!~1,!%^Z93!%^Z$3n!xe%!~1+gp!~6~!~6]!~1%k!~1&g!~1&c!#Id:d!yq8e!yq3E!yq>!%Rj13!%Zp43!%Zp+41!yq7]!yq+]!yq4!%Rs23eO2S4t!yq<!%Rv/o!sh+4t!sC&!yq/!%[&=4!%[&?3!%[&&!'}B>!vq0f!vq3F!vq>f!vq2!%V]43!%V]+42!vq7^!vq+^!vq4b!vq3fO2S4u!vq<b!vq-40!sh+4u!sC&!vq-4!%Vo=4!%Vo?4!%Vo&!'uQ<!}b+4!%VO94!%VO$42!xK%!}b+kp!}g~!}g]!}b%o!}b&k!}b&g!}b;h!yY3H!yY>!%Kb13!%R_43!%R_+45!yY7a!yY+a!yY4!%Kk23iO2S4v!yY<!%Kn-43!sh+4v!sC&!yY/!%Rq=4!%Rq?4!%Rq&!'pz<!vB0j!vB2!%N~43!%N~+46!vB7b!vB+b!vB4f!vB3jO2S4w!vB<f!vB/4!sh+4w!sC&!vB/!%O8=4!%O8?4!%O8&!'hY:!|s,!%Np94!%Np$46!wr%!|s+op!|x~!|x]!|s$23!|s&o!|s&k!#Fb2!y&'!%KW13!%KW43!%KW+49!y&7e!y&+e!y&4!%Do23mO2S4x!y&<!%Dr-47!sh+4x!sC&!y&/!%Ki=4!%Ki?4!%Ki&!'cR:!uu0!%Gp43!%Gp+4:!v07f!v0+f!v04j!v03nO2S4y!v0<j!v0/8!sh+4y!sC&!v0/!%H&=4!%H&?4!%H&&!'Zy8!|2,!%Gb94!%Gb$4:!w^%!|2'43p!|7~!|7]!|2%7!|2%23!|2&o!#:#2!x]'!,m=43!%D@+4=!xp7i!xp+i!xp4!%=m241O2S4z!xp<!%=p-4;!sh+4z!sC&!xp/!%DR=4!%DR?4!%DR&!'UO8!us0!%@Y+4>!us7j!us+j!us4n!us32O2S4{!us<n!us/<!sh+4{!sC&!us/!%@k=4!%@k?4!%@k&!'LP6!{c,!%@K94!%@K$4>!wG%!{c+7p!{h~!{h]!{c%;!{c&7!{c%23!{c;!,Zi+4@!x[7m!x[+m!x[321!x[35O2S4|!x[;21!x[/?!sh+4|!sC&!x[/!%=8=4!%=8?4!%=8&!'Ff6!uT3n!uT+n!uT42!uT36O2S4}!uT<2!uT/@!sh+4}!sC&!uT/!%9G=4!%9G?4!%9G&!'=?4!{/,!%9#94!%9#$4B!v~%!{/+;p!{4~!{4]!{/%?!{/&;!{/&7!{/3!x<,20!x<'20!x<45!x<39O2S4~!x<<5!x</C!sh+4~!sC&!x</!%5_=4!%5_?4!%5_&!5>D4!u0,6!u03:O2S50!u0<6!u0/D!sh+50p!-N]/!tl'!u0<!%1_?4!%1_%5!'9K2!zD,!%1?94!%1?$4F!vX%!zD+?p!zI~!zI]!zD%C!zD&?!zD&;!#H>2!wp$8!wp3<O2!wm<9!wm/!{X$9!sb0=O2S51p!-@^/!sR%!wz>!%,o?4!%,o%5!5&E2!tf0!+|l-4H!s8$!tf0>O2S52!sP&!tf/!%%b=4!%%b?4!%%b%5!'2A0!y`,!%%B94!%%B$4J!v4%!y`+Cp!ye~!ye]!y`%!%%B%2C!y`&?!y`4!wN&<!wN/!sY$=!wN0AO2S5!tU$!+ja04!$}4=4!$}4?4!$}4%5!4m^0!t$,!u#$>!tT0BO2S54!s>$!tT1!$xa=4!$xa?4!$xa%5!4b--!xz,!$xA94!$xA$4N!ux%!xz+Gp!y#~!y#]!xz%!$xA%2!$xA%2!$xA2!vL%Np!+C~$!w<-DO!}7$!+Y]04!$t&=4!$t&?4!$t&%!t-+EO!}A/!t0,!$oV=4!$oV?4P!t02F!t0-!xK,!$o@94!$o@$4R!u\%!xK+Kp!xP~!xP]!xK%!$o@%2!$o@%2G!xK8!+Gj=4!$jh?4S!vp2I!vp/!ss5!$e}?4T!ss2J!ss+!wc,!$eg94!$eg$4V!tc$!wc,Op!wh~!wh]!wc%!$eg%2!$eg%2!$eg2!v[2!+&2?4W!v[2M!v[,!sJ+X!sJ2N!sJ&!v},!$\$94!$\$$4Z!tV%!v}+Sp!w&~!w&]!v}%!$\$%2!$\$%2!$\$2!v2%Z!v22Q!v2&g01<>g01>2Q1Ng01?Z!sb$g01AFQ2nQ14Q11O2S55p+04!3HR-g01C6Q11Q2Rg01D^S56!v\%^p+04]O4g01FOS57Q11!w=&\!su%Q13Q14p-0f2i2\1en0112\0000pB!s+012\S58O4Q!tL%[Q2p!sh%!6O?$r!s3,O2i2]1!6G=$!'XC+!|6%Rp!#:J&Jp!#G2&Bp!#Vc&:p!#h^&2p!#}A&jp!$<'&bp!$Tq&Zp!$oo&Rp!%4]&Jp!%RC&Bp!%q$&:p!&9H&2p!&]m&jp!',w&bp+02^!x#%Z!x#&V!x#&R!x#,S59g01H>!v}%Q56g01J@g01LEg01N!u>$_!vp$!w2$Q58!ud~!udcp!'tA&!'h`0!y>$!'heF!-]2x9f5f1f0p$1EQ55!{Q+!7%D$Q!zt/`Q58f2f1f0O!~D$_!zE,3!zE/3O!7%X%!'Qw&^3ms'pB112^i2_4RNG!s4%_f0!t;014!t>0dQ58g01POS5:!{H'f3O4!t'$!tP$c!tP+Q!sI+1f4O4S5;!t`-Q5;O3f3f2!ta'f3!|y012^!s+$_i2`1!6PS$`!}+%!uc$2n200112]00012012\!sF'`O!-ZE+4\!#6J9^!~l%]p+04ZQ59O6ei2a4SP4!6T>$ai2b3RG!tW%b!t@-00001012!s/$00i2c1H!sK$ci2d2RW!s2$d!sW=!sR'e4RIMG!s4$e!sT'11!sT;f4RSTK!s4$f!t&+!sT<g2K!tb%g!sREh2LO!s2$h!sREi2H!6ZV$i!sREj3H!6Vw%j!sSEk3H!6VP%k!v&El2MI!s2$l!t#Em2GU!s2$m!sREn2G!wV%n!sREo3SE!6\{$o!sSEp3SO!sS%p!sSEq3SE!u%%q!v%Er3SO!sS%r!sSEs4SIN!tV%s!tVEt3SIN!s3$t!t%Eu3OFL!s3$u!sSEv3DS!z1%v!tUEw3GCX!s3$w!t$Ex4FINZ!s4$x!sTEy2FA!s2$y!sREz2G!vX%z!sRE{3COV!s3${!sSE|3AT!uV%|!v'E}4LIBC!s4$}!t%E~3EX!w[%~!sSD303TIDpB0130!sSE12ST!sR$1!u&D323PRE!sS$2!sSCp+02^f0O6i332H!s;$33!t\20!s[13!#HV$!tV&i341x!t-+!sQ$134!sQ1!tT3!sL93!sLH4!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sLH;!sLH<!sLH=!sLH>!sLH?!sLH@!sLHA!sLHB!sLHC!sLHD!sLHE!sLHF!sLHG!sLHH!sLHI!sLHJ!sLHK!sLHL!sLHM!sLHN!sLHO!sLHP!sLHQ!sLHR!sLHS!sLHT!sLHU!sLHV!sLHW!sLHX!sLHY!sLHZ!sLA2ci351Q!sW$!6vl$[i363RNG!s9$6i371s!s1$7i384code!s4$8i393FO!#:x$9o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma atarget_alloc_init_spec : forall RNG (bitmap : Z) (s : APS)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem),
  implMA RNG (alloc_initA AAllocAsan bitmap) s
        (fun _ s' RNG' ms' => RNG' = RNG /\ s' = s /\
           ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom bsegs))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ATARGET_ALLOC_INIT) fc None m (seg_rom bsegs)).
Proof.
  intros. unfold alloc_initA, Adapter.target_alloc_init, ATARGET_ALLOC_INIT. apply implMA_ret.
  step. apply evtF_done. repeat split; reflexivity.
Qed.

(* [comment removed for export] *)
Lemma atarget_alloc_count_spec : forall RNG (s : APS)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem),
  implMA RNG (alloc_countA AAllocAsan) s
        (fun r s' RNG' ms' => RNG' = RNG /\ s' = s /\ r = 0 /\
           ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom bsegs))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ATARGET_ALLOC_COUNT) fc None m (seg_rom bsegs)).
Proof.
  intros. unfold alloc_countA, Adapter.target_alloc_count, ATARGET_ALLOC_COUNT. apply implMA_ret.
  step. step. apply evtF_done. repeat split; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section DrvStmts.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).

  (* [comment removed for export] *)

  Definition dmalloc_post (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (st : astate) (LB : list ablock) (n lo : Z) (m : amem)
      (r : astate * option AsanCtrl.aptr) (RNG' : footprint) : machine_state -> Prop :=
    fun ms' => fp_le RNG RNG' /\ exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
      /\ aheap_pres CI LB (bv_unsigned sp) m m' /\ astk_shadow_pres (bv_unsigned sp) m m'
      /\ match snd r with
         | None => False
         | Some p => exists A junk,
             a0 = Z_to_bv 64 A /\ ablock_range A n
             /\ AHEAP AI L RNG' (fst r) (HB p A n :: LB) m'
             /\ rw_cells bsegs m' A [CB (Z.to_nat n) junk]
             /\ rng RNG' A n /\ rng RNG' (shad A) (shlen (n + 7))
             /\ (is_primary n = false -> A = AsanCtrl.aptr_addr (fst r) p)
         end.

  Definition dmalloc_stmt : Prop :=
    forall (L : alayout) (RNG : footprint)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (n lo : Z) (RESV : list (Z * Z)),
      AHEAP AI L RNG st LB m -> mem_inv bsegs m ->
      stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AMALLOC_STACK ->
      tp = Z_to_bv 64 ATP -> a0 = Z_to_bv 64 n -> 1 <= n <= AREQMAX ->
      bv_unsigned s0 <= bv_unsigned sp -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC -> bv_unsigned sp mod 16 = 0 ->
      In [AMALLOC_PC; bv_unsigned ra] (al_U L) -> In [AMALLOC_PC] (al_U L) ->
      rng RNG lo (al_top L - lo) ->
      bv_unsigned sp < 2^47 -> rng RNG lo (bv_unsigned sp - lo) ->      (* [comment removed for export] *)
      aresv_ok L RESV ->                                            (* [comment removed for export] *)
      implS bsegs RNG (aembed ATOP (AsanCtrl.amalloc ATOP RESV st n))
            (epostF (dmalloc_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m))
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AMALLOC_SYM) fc None m (seg_rom bsegs)).

  Definition dfree_post (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (st : astate) (LB : list ablock) (p : AsanCtrl.aptr) (lo : Z) (m : amem)
      (r : astate) (RNG' : footprint) : machine_state -> Prop :=
    fun ms' => fp_le RNG RNG' /\ exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
      /\ aheap_pres CI (lb_remove p LB) (bv_unsigned sp) m m' /\ astk_shadow_pres (bv_unsigned sp) m m'
      /\ AHEAP AI L RNG' r (lb_remove p LB) m'.

  Definition dfree_stmt : Prop :=
    forall (L : alayout) (RNG : footprint)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (p : AsanCtrl.aptr) (A n lo : Z),
      AHEAP AI L RNG st LB m -> In (HB p A n) LB -> mem_inv bsegs m ->
      stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
      tp = Z_to_bv 64 ATP -> a0 = Z_to_bv 64 A ->
      bv_unsigned s0 <= bv_unsigned sp -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AFREE_PC -> bv_unsigned sp mod 16 = 0 ->
      In [AFREE_PC; bv_unsigned ra] (al_U L) -> In [AFREE_PC] (al_U L) ->
      rng RNG lo (al_top L - lo) ->
      bv_unsigned sp < 2^47 -> rng RNG lo (bv_unsigned sp - lo) ->      (* [comment removed for export] *)
      implS bsegs RNG (aembed ATOP (AsanCtrl.afree st (Some p)))
            (epostF (dfree_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB p lo m))
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AFREE_SYM) fc None m (seg_rom bsegs)).

  Definition dfree_null_post (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (st : astate) (LB : list ablock) (lo : Z) (m : amem) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
      /\ aheap_pres CI LB (bv_unsigned sp) m m' /\ astk_shadow_pres (bv_unsigned sp) m m'
      /\ AHEAP AI L RNG st LB m'.

  Definition dfree_null_stmt : Prop :=
    forall (L : alayout) (RNG : footprint)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (lo : Z),
      AHEAP AI L RNG st LB m -> mem_inv bsegs m ->
      stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
      tp = Z_to_bv 64 ATP -> a0 = Z_to_bv 64 0 ->
      bv_unsigned s0 <= bv_unsigned sp -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AFREE_PC -> bv_unsigned sp mod 16 = 0 ->
      In [AFREE_PC; bv_unsigned ra] (al_U L) -> In [AFREE_PC] (al_U L) ->
      rng RNG lo (al_top L - lo) ->
      bv_unsigned sp < 2^47 -> rng RNG lo (bv_unsigned sp - lo) ->      (* [comment removed for export] *)
      evtF bsegs RNG (dfree_null_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB lo m)
           (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 AFREE_SYM) fc None m (seg_rom bsegs)).

  (* [comment removed for export] *)
  Definition ashenv_law : Prop := forall L RNG st LB m, AHEAP AI L RNG st LB m -> ashenv m.

  (* [comment removed for export] *)
  Lemma ashenv_law_holds : ashenv_law.
  Proof.
    intros L RNG st LB m AH. pose proof (AI_rtcells AI _ _ _ _ _ AH) as RT. unfold artcells in RT. decompose [and] RT.
    unfold ashenv. repeat match goal with |- _ /\ _ => split end; assumption.
  Qed.

  (* [comment removed for export] *)
  Lemma dmalloc_M : dmalloc_stmt -> forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : amem) (s : APS) (LB : list ablock) (n lo : Z),
    AHEAP AI L RNG (aps_m s) LB m -> mem_inv bsegs m ->
    stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AMALLOC_STACK ->
    tp = Z_to_bv 64 ATP -> a0 = Z_to_bv 64 n -> 1 <= n <= AREQMAX ->
    bv_unsigned s0 <= bv_unsigned sp -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC -> bv_unsigned sp mod 16 = 0 ->
    In [AMALLOC_PC; bv_unsigned ra] (al_U L) -> In [AMALLOC_PC] (al_U L) ->
    rng RNG lo (al_top L - lo) ->
    bv_unsigned sp < 2^47 -> rng RNG lo (bv_unsigned sp - lo) ->      (* [comment removed for export] *)
    aps_ok L s ->
    implMA RNG (amalloc_M n) s
      (fun r s' RNG' ms' => aps_rest s' = aps_rest s
         /\ dmalloc_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (aps_m s) LB n lo m (aps_m s', r) RNG' ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AMALLOC_SYM) fc None m (seg_rom bsegs)).
  Proof.
    intros DM. intros. lazymatch goal with H : aps_ok _ _ |- _ => destruct H as [HRV HAT] end.
    apply implMA_amalloc; [exact HAT|]. eapply implF_epost_mono; [eapply DM; eauto|].
    cbv beta. intros [st' r] RNG' ms' PO. split; [reflexivity| exact PO].
  Qed.

  Lemma dfree_M : dfree_stmt -> forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : amem) (s : APS) (LB : list ablock) (p : AsanCtrl.aptr) (A n lo : Z),
    AHEAP AI L RNG (aps_m s) LB m -> In (HB p A n) LB -> mem_inv bsegs m ->
    stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
    tp = Z_to_bv 64 ATP -> a0 = Z_to_bv 64 A ->
    bv_unsigned s0 <= bv_unsigned sp -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AFREE_PC -> bv_unsigned sp mod 16 = 0 ->
    In [AFREE_PC; bv_unsigned ra] (al_U L) -> In [AFREE_PC] (al_U L) ->
    rng RNG lo (al_top L - lo) ->
    bv_unsigned sp < 2^47 -> rng RNG lo (bv_unsigned sp - lo) ->      (* [comment removed for export] *)
    aps_ok L s ->                                                 (* [comment removed for export] *)
    implMA RNG (afree_M p) s
      (fun _ s' RNG' ms' => aps_rest s' = aps_rest s
         /\ dfree_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (aps_m s) LB p lo m (aps_m s') RNG' ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AFREE_SYM) fc None m (seg_rom bsegs)).
  Proof.
    intros DF. intros. lazymatch goal with H : aps_ok _ _ |- _ => destruct H as [HRV HAT] end.
    apply implMA_afree; [exact HAT|]. eapply implF_epost_mono; [eapply DF; eauto|].
    cbv beta. intros st' RNG' ms' PO. split; [reflexivity| exact PO].
  Qed.

  (* [comment removed for export] *)
  Lemma aunw_drv : forall m L RNG lo PC (sp s0 ra : word),
    bv_unsigned s0 <= bv_unsigned sp -> bv_unsigned sp < 2^47 ->
    In [PC; bv_unsigned ra] (al_U L) -> In [PC] (al_U L) -> rng RNG lo (al_top L - lo) ->
    aunw m L RNG lo PC sp s0 ra [].
  Proof.
    intros m L RNG lo PC sp s0 ra Hs0 Hsp U2 U1 R. unfold aunw.
    destruct (Z.lt_ge_cases (bv_unsigned sp + 16) (al_top L)) as [LT|GE].
    - left. split; [exact LT|]. split; [apply uc_stop; lia|]. split; [cbn; lia|]. split; [exact U2| exact R].
    - right. split; [lia|]. split; [exact Hsp| exact U1].
  Qed.

  Lemma astk_shadow_pres_of_aheap_pres : forall LB (sp : Z) m m',
    aheap_pres CI LB sp m m' -> sp <= 2^47 -> astk_shadow_pres sp m m'.
  Proof.
    intros LB sp m m' HP Hsp a Ha. unfold shad, AsanEmbed.ASHOFF in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2^3) with 8 in Ha.
    destruct (HP a) as [E _]; [lia| | exact E].
    right. right. right. exists (8 * (a - 2147450880)). split.
    - left. atop_facts. pose proof ATOP_al16. Z.div_mod_to_equations. lia.
    - unfold shad, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. pose proof ATOP_al16. Z.div_mod_to_equations. lia.
  Qed.

  Theorem dmalloc_of_AI : dmalloc_stmt.
  Proof.
    unfold dmalloc_stmt. intros until RESV. intros AH MI ST BOT LO TP A0 N S0 RA RA' SP16 U2 U1 RT SP47 RS ROK.
    eapply implF_epost_mono.
    - eapply (AI_malloc AI) with (tr := []); try eassumption.
      + apply aunw_drv; assumption.
      + lia.
    - cbv beta. intros [st' r] RNG' ms' (LE & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MI' & ST' & HP & RR).
      split; [exact LE|]. exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [reflexivity|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact HP|].
      split; [eapply astk_shadow_pres_of_aheap_pres; [exact HP| lia]| exact RR].
  Qed.

  Theorem dfree_of_AI : dfree_stmt.
  Proof.
    unfold dfree_stmt. intros until lo. intros AH IN MI ST BOT LO TP A0 S0 RA RA' SP16 U2 U1 RT SP47 RS.
    eapply implF_epost_mono.
    - eapply (AI_free AI) with (tr := []); try eassumption.
      + apply aunw_drv; assumption.
      + lia.
    - cbv beta. intros st' RNG' ms' (LE & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MI' & ST' & HP & AH').
      split; [exact LE|]. exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [reflexivity|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact HP|].
      split; [eapply astk_shadow_pres_of_aheap_pres; [exact HP| lia]| exact AH'].
  Qed.

  Theorem dfree_null_of_AI : dfree_null_stmt.
  Proof.
    unfold dfree_null_stmt. intros until lo. intros AH MI ST BOT LO TP A0 S0 RA RA' SP16 U2 U1 RT SP47 RS.
    eapply evtF_mono.
    - eapply (AI_free_null AI) with (tr := []); try eassumption.
      + apply aunw_drv; assumption.
      + lia.
    - cbv beta. intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MI' & ST' & HP & AH').
      exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [reflexivity|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact HP|].
      split; [eapply astk_shadow_pres_of_aheap_pres; [exact HP| lia]| exact AH'].
  Qed.
End DrvStmts.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section TargetRun.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).

  (* [comment removed for export] *)
  Definition atrun_cells0 (m : amem) : Prop :=
    rw_cells bsegs m AINIT_FLAG [C1 (Z_to_bv 8 0)]
    /\ rw_cells bsegs m AAEF_INCB [C1 (Z_to_bv 8 0)]                                   (* [comment removed for export] *)
    /\ atx_cells1w m                                                                  (* [comment removed for export] *)
    /\ (exists cdt thr sec tm1, rw_cells bsegs m ALIBC [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1]).   (* [comment removed for export] *)

  (* [comment removed for export] *)
  Definition atrun_ivs : list (Z * Z) :=
    [(RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024); (AINIT_FLAG, AINIT_FLAG + 5); (AATX, AATX + AATX_N); (0x60c200, 0x60c200 + 262144)].   (* [comment removed for export] *) (* [comment removed for export] *)

  Fixpoint rin_ivs (ivs : list (Z * Z)) (a : Z) : Prop :=
    match ivs with [] => False | (lo, hi) :: ivs' => (lo <= a < hi) \/ rin_ivs ivs' a end.

  (* [comment removed for export] *)
  Definition adrv_pres (LB : list ablock) (SP : Z) (m m' : amem) : Prop :=
    forall a, 0 <= a < 2^64 -> (aclient_addr CI LB SP a \/ (shad ATOP <= a < shad SP)) -> ~ rin_ivs atrun_ivs a ->
      m' (wa a) = m (wa a) /\ (wview bsegs m (wa a) <> None -> wview bsegs m' (wa a) <> None).

  Lemma adrv_pres_refl : forall LB SP m, adrv_pres LB SP m m.
  Proof. intros LB SP m a _ _ _. auto. Qed.

  Lemma adrv_pres_trans : forall LB SP m1 m2 m3, adrv_pres LB SP m1 m2 -> adrv_pres LB SP m2 m3 -> adrv_pres LB SP m1 m3.
  Proof.
    intros LB SP m1 m2 m3 H1 H2 a Ha Hc Hx. destruct (H1 a Ha Hc Hx) as [E1 W1]. destruct (H2 a Ha Hc Hx) as [E2 W2].
    split; [congruence| auto].
  Qed.

  (* [comment removed for export] *)
  Definition atarget_run_postA (L : alayout) (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (s : APS) (LB : list ablock) (lo : Z) (canary : word) (m : amem)
      (r : Z) (s' : APS) (RNG' : footprint) : machine_state -> Prop :=
    fun ms' => fp_le RNG RNG' /\ exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (F' : bvmap 5 word) (fc' : bv 32) (m' : amem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom bsegs)
      /\ 0 <= r <= 78                                            (* [comment removed for export] *)
      /\ mem_inv bsegs m' /\ frm0 fc' /\ stk bsegs m' lo (bv_unsigned sp)
      /\ adrv_pres LB (bv_unsigned sp) m m'
      /\ AHEAP AI L RNG' (aps_m s') LB m'
      /\ stdout_file m' (aps_so s')
      /\ ssp_cells m' canary
      /\ aps_ok L s'                                            (* [comment removed for export] *)
      /\ atx_cellsR m'.                                          (* [comment removed for export] *)

  Variable rng_fs : alayout -> footprint -> Prop.

  (* [comment removed for export] *)
  Definition atarget_run_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (rstk : region)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem)
           (s : APS) (LB : list ablock) (p : AsanCtrl.aptr) (A cap Lc : Z) (content : list Z) (lo : Z) (canary : word),
      AHEAP AI L RNG (aps_m s) LB m -> In (HB p A cap) LB -> (forall b, In b LB -> exists p' A' n', b = HB p' A' n') ->
      bytes_at bsegs m A (map (Z_to_bv 8) content) -> Forall (fun c => 0 <= c < 256) content ->
      zlength content <= cap -> cap <= 2^26 -> 0 <= Lc -> 6 + Lc <= zlength content ->
      atrun_cells0 m -> harness_invA m ->
      stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - ATARGET_RUN_STACK ->
      bv_unsigned sp + 128 = al_sp0 L -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2^47 ->     (* [comment removed for export] *)
      mem_inv bsegs m -> frm0 fc ->
      stdout_file m (aps_so s) -> ssp_cells m canary ->
      aps_ok L s ->                                   (* [comment removed for export] *)
      (* [comment removed for export] *)
      rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk -> ATOP <= r_rlo rstk -> rodata_sh0 m -> rclean m RBstdout ->
      tp = Z_to_bv 64 ATP ->
      a0 = Z_to_bv 64 (A + 2) -> a1 = Z_to_bv 64 Lc -> a2 = Z_to_bv 64 (A + 6 + Lc) -> a3 = Z_to_bv 64 (zlength content - 6 - Lc) ->
      (* [comment removed for export] *)
      HU L -> In [AMALLOC_PC; 0x8c7dc] (al_U L) -> In [AFREE_PC; 0x8c870] (al_U L) -> In [AMALLOC_PC] (al_U L) -> In [AFREE_PC] (al_U L) ->
      (* [comment removed for export] *)
      rng RNG lo (bv_unsigned sp + 128 - lo) -> rng RNG lo (al_top L - lo) -> rng_aimg RNG -> rng_aimg_sh RNG -> rng_fs L RNG ->
      rrng RNG rstk -> rrng RNG RFMT -> rrng RNG RBstdout ->
      implMAC RNG (runAC AAllocAsan (if 0 <? Lc then znth content 2 else 0) (skipn (Z.to_nat (6 + Lc)) content)) s
             (atarget_run_postA L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB lo canary m)
             (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 ATARGET_RUN) fc None m (seg_rom bsegs)).
End TargetRun.
End CANSEC1.
