(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation Strings.String.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX Bytes InitMem Mem Cells Frame.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim STree Monad Stdio Driver Adapter Prog AsanCtrl AsanEmbed ProgA AsanProgDeps. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.X2W.Spec Require Import AsanHandoffBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow ModelX.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.AS Require Import MainExport MainFactsBoth. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.X2W.AS Require Import MainEntryBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import TopLevel. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.X2W Require Import BothMain.     (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg ABase ABytes RtCells AProto AMalloc_iface AUri_kit AHarness_iface F_syscalls StdioFiles Stdio_kit Stdio_iface MonadF Strnlen_iface AExit F_module_dtor ADriver_iface AD_kit AD_ctx AD_main_A AD_main_B4 AD_main_C. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.X2W.BothW Require Import AD_main AMain_asm. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import AFake_iface ALayout ARepInit_kit. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.X2W.BothW Require Import AD_handoff0.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AD_handoff () := KReplay.lz_vm "##nUI47Corelib4Init9Datatypes3nat00!sE,7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4LibA6ITreeA3alwC:!t5x3X2W5BothW9AMain_asm<A0_init_stmt!v:<4bool00I4ELinuxProcessSemantics?!s<25State5Model!vq/5Lists7ListDef6Forall00I!uey4UnpW2AS:MainExport5pfact00C!t@~!t@18!t@$_ok!tA~W2AS=MainFactsBoth?both_pure_facts!xG25Logic2eq00C56Stdlib6ZArith6BinInt1Z3sub!sC=add!sC=mulK!|U?2!sD=8positive!sKI3K!~+@1!sEA2!~,z3Lib8RunConst4ATOP!~/~!~/%;AD_handoff0=ho_!z4%findK!|k~!|k81!x#G!w`3!zP,!wz=!#43$1C4!z6&!#3T$4List7existsb!w-~!w-5<!w-+eqb!{W@1!wK~!wK93!t@~!t@24zexp04!t?~!t?81!t?~!t?82!t?~!t?83!yj@3!#4ky6Common7RunDraw:atop_range!#9;73and!#9<=2le!~-=list02I!~-'9micromega:ZM!s1';!sw%!uV$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK2!tLN2!s{K5!sOK7!tLN1!s{K4!sO67EnvRing3Pol!#74>!x+$1I!sFA!wx76VarMap1t!wj8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vDC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wv8!t|35!sJF4K!uHL1!xh>5PExpr!y\F3Op2!x38!sp22K!v>A!uvG!#Cq<6option!yF8!sl36!t{E!uFF5!sIE4!v[I1!yo<8B!u&&!sH6!~V-CZ!sT$Checker_sound!sXA=!sX0!sR6!|T&4f!{?5!#C,%or00I45stdpp9bitvector;definitions2bv00!#:^=N02!#9&;6moduloC!t/@;bv_unsigned!#O4~!#O41aallow!tA~!tA6llow_of!#VzzSpec9AsanEmbed6ASHOFF!#Qd~!#Qd38both_vis!#I5~!#I538rng_fakeC!#W|O9m_vm_lazy!#[S~6ModelX2MX!t4~A5ExecF3rng!t4~!t4&5fp_ok!{'~!{'-4shad!t9~!t9-5shlenK!#GA;1!{:~!{::dtls!}v~!tE&5ABase4al_VK!t;~!t;/7alayout!vs|!t@-<ARepInit_kit2LVC;!x5~othW:!x5,7CANSEC14UDRV!ua~!ua&;AFake_iface9afake_rng!ug~!ug=L!ug}!#is64RNG0!u_~!u_<@rng_fs!#k@+".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)
Ltac div8_goal := repeat match goal with |- context [?x / 8] =>
    lazymatch goal with _ : 8 * (x / 8) <= x |- _ => fail | _ => idtac end;
    pose proof (Z.mul_div_le x 8 ltac:(lia)); pose proof (Z.mul_succ_div_gt x 8 ltac:(lia)) end.

Section CANSEC1. Context {rc : runConstT}.
Definition UDRV : list (list Z) :=
  [[AMALLOC_PC; 0x8c4fc]; [AMALLOC_PC; 0x8c550]; [AFREE_PC; 0x8c574]; [AFREE_PC; 0x8c6a4];
   [AMALLOC_PC; 0x8c7dc]; [AFREE_PC; 0x8c870]; [AMALLOC_PC]; [AFREE_PC];
   [AMALLOC_PC; RA_INIT_ZALLOC]; [AMALLOC_PC; RA_UW_ZALLOC]; [AFREE_PC; RA_END_ZFREE_W]; [AFREE_PC; RA_END_ZFREE_S]]%Z.        (* [comment removed for export] *)

(* [comment removed for export] *)
Definition LDRV (V : nat -> Z) (w : bool) : alayout := mkALayout (LV V) w UDRV.   (* [comment removed for export] *)

Lemma HU_LDRV : forall V w, HU (LDRV V w).
Proof. intros V w. unfold HU, LDRV, UDRV. cbn [al_U]. repeat split; cbn; tauto. Qed.

(* [comment removed for export] *)
Definition RSTK0 (usp : Z) : region := mkRegion (ALO usp) (usp + -112) (ALO usp - usp mod 64) (usp - usp mod 64).

Section Handoff.
  Variable AI : AMallocIface.
  Variable rng_fs : alayout -> footprint -> Prop.
  Variable A0 : (nat -> Z) -> alw.
  Hypothesis A0I : A0_init_stmt A0.

  (* [comment removed for export] *)
  Definition aheap_init_stmt : Prop :=
    forall en inp w V m ms mo,
      valid_entry (mkImage bsegs b_init_pc b_phdrs) en inp -> valid_input_either inp -> bmain_open en inp w V m ms mo ->
      atop_of (en_sp en) = ATOP ->
      AHEAP AI (LDRV V w) (AMain_asm.RNG0 A0 V mo) (aps_m (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) ATOP)) [] m.
  Hypothesis AHEAP_INIT : aheap_init_stmt.

  (* [comment removed for export] *)
  Definition aresv_init_stmt : Prop :=
    forall en inp w V m ms mo,
      valid_entry (mkImage bsegs b_init_pc b_phdrs) en inp -> valid_input_either inp -> bmain_open en inp w V m ms mo ->
      aresv_ok (LDRV V w) (resv_of V).
  Hypothesis ARESV_INIT : aresv_init_stmt.

  (* [comment removed for export] *)
  Definition rng_fs_init_stmt : Prop :=          (* [comment removed for export] *)
    forall V w mo, Forall (pfact_ok V) both_pure_facts -> 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP ->
      rng_fs (LDRV V w) (AMain_asm.RNG0 A0 V mo).
  Hypothesis RNGFS_INIT : rng_fs_init_stmt.

  Lemma A0I' : forall V (p : word), bv_unsigned p mod 4096 = 0 -> aallowed (allow_of 2147450880 V both_vis) p -> A0 V p.
  Proof. intros V p H1 H2. apply A0I; assumption. Qed.

  Theorem apat_main_extract : forall en inp w V m ms mo,
    valid_entry (mkImage bsegs b_init_pc b_phdrs) en inp -> valid_input_either inp -> bmain_open en inp w V m ms mo ->
    atop_of (en_sp en) = ATOP ->
    exists L, apat_mainA AI rng_fs L (AMain_asm.RNG0 A0 V mo) inp (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) ATOP) ms.
  Proof.
    intros en inp w V m ms mo VE VI AM HA. exists (LDRV V w).
    pose proof (AHEAP_INIT en inp w V m ms mo VE VI AM HA) as AH. pose proof (ARESV_INIT en inp w V m ms mo VE VI AM) as ARK.
    destruct en as [sp brk0 mbase rdraw]. rewrite (valid_entry_either _ _ _ _ _ _ _ _ VI) in VE. destruct VE as (VSP & _ & _ & FITS & LOK). cbn [en_sp en_draw en_mmap_base] in *.
    (* a worker : the launch conjunct gives the block's geometry, the stack VMA's end (page aligned,
       at most 2^47) and the image's no-wrap bound *)
    pose proof (geom_of_launch Sv48 inp sp brk0 mbase rdraw LOK) as GEOM.
    pose proof (top_of_launch inp sp brk0 mbase rdraw LOK) as THI. change sp_window_hi with (2^47) in THI.
    assert (T8 : bv_unsigned (ed_top rdraw) mod 8 = 0).
    { pose proof LOK as LOK0. cbn [entry_launch_ok_va] in LOK0. destruct LOK0 as ((TM & _ & _) & _ & _).
      unfold page_size in TM. Z.div_mod_to_equations. lia. }
    pose proof (entry_stack_image_no_wrap Sv48 inp mbase b_phdrs (Z_to_bv 64 (Z.of_N b_init_pc)) sp brk0 rdraw LOK) as NW.
    destruct VSP as (SPLO & SPHI & SP16). unfold sp_window_lo in SPLO. unfold sp_window_hi in SPHI. unfold entry_stack_fits, sp_window_hi in FITS.
    pose proof VI as (VARGV & VENVP & _).
    destruct AM as (Hms & HVR & PIN & HMF & HPF & HAF & MI & ST & HID & SH0 & AMOD).   (* a worker : + HAF *) cbn [en_sp en_brk en_draw] in *.
    apply Forall_app in HMF as [HM HMW]. apply Forall_app in HPF as [HP HPW].
    destruct PIN as (PV0 & PV6 & PV10 & USP & PV1 & PV2 & PV3 & PV7 & PV4 & PV5 & PV8 & PV9 & PV11).   (* + V 11 *)
    unfold atop_of in HA.
    set (usp := bv_unsigned sp) in *.
    set (argv := in_argv inp) in *. set (envp := in_envp inp) in *.
    set (RNG := AMain_asm.RNG0 A0 V mo).
    assert (HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP) by (rewrite USP; exact HA).   (* [comment removed for export] *)
    assert (USP3 : 32768 * V 0%nat + (16 * V 6%nat + 4096 * V 10%nat) = usp) by (clear - USP; lia).                  (* [comment removed for export] *)
    pose proof (A0I' V) as AL. change (A0 V) with (A0 V) in AL.
    assert (RNGE : RNG = fp_ok (m_vm_lazy (MX mo [])) (A0 V)) by reflexivity.
    (* [comment removed for export] *)
    pose proof (tid_range V HP) as TID.
    pose proof (argc_pos := proj1 VARGV). cbv beta in argc_pos.
    assert (SPAN24 : usp + 24 <= 2^47).
    { (* a worker : usp + 24 <= str_base <= the stack VMA's end <= 2^47 *)
      pose proof (sb_ge inp mbase b_phdrs (Z_to_bv 64 (Z.of_N b_init_pc)) sp rdraw GEOM) as SG. unfold str_base in SG. pose proof (lsb_eq (in_argv inp) (in_envp inp) (in_execfn inp)).
      pose proof (total_arg_bytes_nonneg (in_argv inp)). pose proof (total_arg_bytes_nonneg (in_envp inp)). subst usp argv envp. lia. }
    assert (USPLO : ATOP + 8388608 <= usp) by (subst usp; lia).
    assert (GEO : ATOP <= ALO usp /\ ALO usp + 6144512 = usp /\ KHIGH <= ALO usp) by (unfold ALO, KHIGH in *; lia).   (* a worker : a worker's ALO *)
    destruct GEO as (G1 & G2 & G3).
    assert (SPG : usp = al_sp0 (LDRV V w)) by (unfold LDRV; rewrite LV_sp0; lia).
    assert (TOPR : usp - 160 <= al_top (LDRV V w) <= 2^47).
    { unfold al_top. rewrite <- SPG. unfold page_round_up_Z, page_size. Z.div_mod_to_equations. lia. }
    assert (TOPR' : al_top (LDRV V w) <= usp + 3935) by (unfold al_top; rewrite <- SPG; unfold page_round_up_Z, page_size; Z.div_mod_to_equations; lia).
    assert (BOT : ATOP + 4096 <= ALO usp) by (unfold ALO; lia).
    assert (M64 : 0 <= usp mod 64 < 64 /\ (usp - usp mod 64) mod 64 = 0 /\ (ALO usp - usp mod 64) mod 64 = 0).
    { unfold ALO. Z.div_mod_to_equations. lia. }
    destruct M64 as (M64a & M64b & M64c).
    (* [comment removed for export] *)
    assert (IMGHI : usp + Z.of_nat (length (entry_stack_image inp mbase b_phdrs (Z_to_bv 64 (Z.of_N b_init_pc)) sp rdraw)) <= 2^64) by (subst usp; lia).
    (* a worker : amain_at's hidden range reaches the whole strings block *)
    assert (HID' : forall z, str_base (ed_top rdraw) argv envp (in_execfn inp) <= z < str_base (ed_top rdraw) argv envp (in_execfn inp) + Z.of_nat (length (SBLK inp)) ->
                     m (wa z) = wrap_mem inp mbase b_phdrs (Z_to_bv 64 (Z.of_N b_init_pc)) sp rdraw (wa z)).
    { intros z Hz. apply HID. unfold hidden_arg. cbn [en_sp en_draw]. right.
      rewrite SBLK_end in Hz. unfold Wpad. cbn [en_sp en_draw].
      pose proof (pad_len_eq _ _ _ _ _ _ GEOM) as PL. unfold str_base, head_len in *. subst argv envp usp. lia. }
    (* a worker : str_base in amain_at's variables (V 4 = the pad, V 11 = the parity, 27 + 2 r auxv pairs) *)
    assert (SBV : str_base (ed_top rdraw) argv envp (in_execfn inp) = 32768 * V 0%nat + (8 * V 1%nat + (8 * V 2%nat + (V 4%nat + (16 * V 6%nat + (4096 * V 10%nat + 8 * V 11%nat))))) + (472 + 32 * AsanPlanCore.APC.rseq_z (kb_rseq (in_kernel inp)))).
    { pose proof (pad_len_eq _ _ _ _ _ _ GEOM) as PL. pose proof (head_len_eq (kb_rseq (in_kernel inp)) (in_argv inp) (in_envp inp)) as HL.
      assert (AXC : Z.of_nat (auxv_count (kb_rseq (in_kernel inp))) = 27 + 2 * AsanPlanCore.APC.rseq_z (kb_rseq (in_kernel inp)))
        by (unfold auxv_count, AsanPlanCore.APC.rseq_z; destruct (kb_rseq (in_kernel inp)); reflexivity).
      unfold Wpad in PV4. cbn [en_sp en_draw] in PV4. unfold gap_len in HL. unfold argc, envc in HL.
      unfold str_base. subst argv envp usp. rewrite PV1, PV2, PV4, PV11. lia. }
    (* [comment removed for export] *)
    assert (A0S : exists s0, nth_error argv 0 = Some s0 /\ nth 0 argv [] = s0).
    { subst argv. destruct (in_argv inp) as [|a l]; [cbn in argc_pos; lia|]. exists a. split; reflexivity. }
    destruct A0S as (s0 & Hn0 & En0).
    destruct (arg_pack V inp mbase b_phdrs (Z_to_bv 64 (Z.of_N b_init_pc)) sp rdraw m HM HP GEOM IMGHI T8 THI USPLO HAT HID' 0 s0 Hn0)
      as (off0 & slack0 & RA0 & Hp0 & Ho0 & BY0 & SL0 & P024 & SC0 & LT0 & IR0 & RLO0 & RLO0' & RHI0 & END0).
    fold argv envp in Hp0, BY0, SL0, P024, IR0, END0.   (* a worker : arg_pack states its block over in_argv inp *)
    assert (Eoff0 : off0 = 0).
    { subst argv. destruct (in_argv inp) as [|a l]; [discriminate|]. cbn in Hp0. injection Hp0. lia. }
    (* [comment removed for export] *)
    assert (A1S : exists P1 (slack1 : list byte) (RA1 : region),
              2 <= Z.of_nat (length argv) ->
              P1 = str_base (ed_top rdraw) argv envp (in_execfn inp) + Z.of_nat (length s0) + 1
              /\ bytes_at bsegs m P1 (nth 1 argv [] ++ Z_to_bv 8 0 :: slack1)
              /\ (- (P1 + Z.of_nat (length (nth 1 argv [])) + 1)) mod 8 <= zlength slack1
              /\ usp + 24 <= P1
              /\ shclean m (r_lo RA1) (r_hi RA1) (r_rlo RA1) (r_rhi RA1) /\ r_lo RA1 < r_hi RA1
              /\ inreg RA1 P1 (Z.of_nat (length (nth 1 argv [])) + 1 + zlength slack1)
              /\ usp + -112 <= r_rlo RA1 /\ ATOP <= r_rlo RA1 /\ r_rhi RA1 <= 2^47
              /\ P1 + Z.of_nat (length (nth 1 argv [])) + 1 + zlength slack1 <= 2^47).
    { destruct (nth_error argv 1) as [s1|] eqn:Hn1.
      - destruct (arg_pack V inp mbase b_phdrs (Z_to_bv 64 (Z.of_N b_init_pc)) sp rdraw m HM HP GEOM IMGHI T8 THI USPLO HAT HID' 1 s1 Hn1)
          as (off1 & slack1 & RA1 & Hp1 & Ho1 & BY1 & SL1 & P124 & SC1 & LT1 & IR1 & RLO1 & RLO1' & RHI1 & END1).
        assert (En1 : nth 1 argv [] = s1) by (apply nth_error_nth; exact Hn1).
        assert (Eoff1 : off1 = Z.of_nat (length s0) + 1).
        { clear - Hp1 Hn0 Hn1. subst argv. destruct (in_argv inp) as [|a [|b l]]; try discriminate. cbn in Hn0, Hp1. injection Hn0 as ->. injection Hp1. lia. }
        exists (str_base (ed_top rdraw) argv envp (in_execfn inp) + off1), slack1, RA1. intros _. rewrite En1. subst off1.
        repeat match goal with |- _ /\ _ => split end; try assumption. all: lia.
      - exists 0, [], RA0. intros H2. exfalso. apply nth_error_None in Hn1. lia. }
    destruct A1S as (P1 & slack1 & RA1 & A1F).
    (* [comment removed for export] *)
    unfold apat_mainA.
    exists usp, (V 44%nat), (Z_to_bv 64 (usp + 8)), (Z_to_bv 64 (Z.of_nat (length argv))), (Z_to_bv 64 BMAIN), (Z_to_bv 64 (usp + 8 * Z.of_nat (length argv) + 16)),
           (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0).
    exists (RSTK0 usp), (Z_to_bv 64 (V 45%nat)), (str_base (ed_top rdraw) argv envp (in_execfn inp)), P1, slack0, slack1, RA0, RA1.   (* [comment removed for export] *)
    unfold RSTK0. cbn [r_lo r_hi r_rlo r_rhi].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact SP16|]. split; [exact USPLO|]. split; [exact SPAN24|].
    split; [lia|]. split; [exact SPG|]. split; [exact BOT|].
    (* [comment removed for export] *)
    do 8 (split; [unfold LDRV, UDRV; cbn; tauto|]). split; [apply HU_LDRV|].
    split; [subst argv; exact VARGV|].
    (* [comment removed for export] *)
    unfold AENTRY. subst ms.
    exists (Z_to_bv 64 (V 1032%nat)), (Z_to_bv 64 (V 1033%nat)), (Z_to_bv 64 (V 1034%nat)),
           (Z_to_bv 64 (usp + 8 * Z.of_nat (length argv) + 16)), (Z_to_bv 64 0x6000000000000000),
           (Z_to_bv 64 (V 1035%nat)), (Z_to_bv 64 (V 1036%nat)), (Z_to_bv 64 (V 1037%nat)), (Z_to_bv 64 (V 1038%nat)),
           (Z_to_bv 64 (V 1039%nat)), (Z_to_bv 64 (V 1040%nat)), (Z_to_bv 64 (V 1041%nat)), (Z_to_bv 64 (V 1042%nat)), m.
    split. { unfold ASTAGE2_RET, AMAIN_PC, BMAIN, ATP, MainEntryBoth.BRA, MainEntryBoth.BGP, MainEntryBoth.BTP, MainEntryBoth.BMAIN. subst argv. replace (usp + -48) with (usp - 48) by lia. reflexivity. }
    (* [comment removed for export] *)
    split. { destruct (stk_split _ _ (usp - ASTK) (ALO usp) usp ST ltac:(unfold ALO, ASTK; lia)) as [_ ST2]. exact ST2. }
    split; [exact MI|].
    (* [comment removed for export] *)
    pose proof (astat_cells V m HM) as AC. pose proof (gdesc_init V m HM) as (GD0 & GD1 & GD2 & GD3 & GD4 & GD5 & GD6 & GD7 & GD8 & GD9 & GD10 & GD11 & GD12 & GD13 & GD14 & GD15 & GD16 & GD17 & GD18 & GD19 & GD20 & GD21 & GD22 & GD23 & GD24 & GD25 & GD26 & GD27 & GD28 & GD29 & GD30 & GD31).
    pose proof (astat_shg0 V m HM) as GS0. pose proof (astat_shg1 V m HM) as GS1. pose proof (astat_shg2 V m HM) as GS2. pose proof (astat_shg3 V m HM) as GS3. pose proof (astat_shg4 V m HM) as GS4. pose proof (astat_shg5 V m HM) as GS5. pose proof (astat_shg6 V m HM) as GS6. pose proof (astat_shg7 V m HM) as GS7. pose proof (astat_shg8 V m HM) as GS8. pose proof (astat_shg9 V m HM) as GS9. pose proof (astat_shg10 V m HM) as GS10. pose proof (astat_shg11 V m HM) as GS11. pose proof (astat_shg12 V m HM) as GS12. pose proof (astat_shg13 V m HM) as GS13. pose proof (astat_shg14 V m HM) as GS14. pose proof (astat_shg15 V m HM) as GS15. pose proof (astat_shg16 V m HM) as GS16. pose proof (astat_shg17 V m HM) as GS17. pose proof (astat_shg18 V m HM) as GS18. pose proof (astat_shg19 V m HM) as GS19. pose proof (astat_shg20 V m HM) as GS20. pose proof (astat_shg21 V m HM) as GS21. pose proof (astat_shg22 V m HM) as GS22. pose proof (astat_shg23 V m HM) as GS23. pose proof (astat_shg24 V m HM) as GS24. pose proof (astat_shg25 V m HM) as GS25. pose proof (astat_shg26 V m HM) as GS26. pose proof (astat_shg27 V m HM) as GS27. pose proof (astat_shg28 V m HM) as GS28. pose proof (astat_shg29 V m HM) as GS29. pose proof (astat_shg30 V m HM) as GS30. pose proof (astat_shg31 V m HM) as GS31.
    pose proof (astat_shd V m HM) as GS32.
    decompose [and] AC.
    split. { unfold ASTAT. repeat match goal with |- _ /\ _ => split end; try assumption. }
    (* [comment removed for export] *)
    split; [exact (stderr_wfile0_init V m HM)|].
    split; [exact (ssp_guard_init V m HM)|].
    split; [split; [exact (atrun_cells0_init' V m HM)| split; [exact (aincb_init V m HM)| split; [exact (atx_cells1w_init V m HM)| exact (alibc_init V m HM)]]]|].      (* [comment removed for export] *)
    split; [exact (harness_sh_init V m HM)|].
    split; [exact (rodata_sh0_init' V m HM)|].
    split. { unfold rclean. cbn [r_lo r_hi r_rlo r_rhi]. split; [| lia]. apply (stack_shclean_init V m HM HP HAT); unfold ALO, Shadow.KEND in *; lia. }
    split; [exact (rclean_stdout_buf_init V m HM)|].
    split; [exact (rclean_stage_init V m HM)|].                                  (* [comment removed for export] *)
    split. { exists (Z_to_bv 64 0). rewrite errno_addr_ATP. exact (errno_init V m HM). }
    split; [exact (stdout_file_init V m HM)|].
    split; [reflexivity|].
    split. { split; [exact ARK| reflexivity]. }                                   (* [comment removed for export] *)
    (* [comment removed for export] *)
    split; [exact AH|].
    (* [comment removed for export] *)
    pose proof (argv_ptrs_init V m _ HAF) as [AP0 AP1].   (* a worker : from asan_argv_facts *)
    split. { unfold AARGV. split; [| split].
      - rewrite USP3 in AP0. cbn [u64s]. rewrite app_nil_r.
        rewrite SBV. exact AP0.
      - unfold astring. fold argv. rewrite En0. rewrite Eoff0, Z.add_0_r in *.
        repeat match goal with |- _ /\ _ => split end; try assumption.
        + unfold F_fmt_fp_lib.zb. rewrite (zbytes_map_unsigned' s0). exact BY0.
        + destruct (arg_facts 0 argv VARGV 0) as [F _]. rewrite En0 in F. exact F.
        + unfold zlength in *. rewrite length_map. exact SL0.
        + destruct (arg_facts 0 argv VARGV 0) as [_ F]. rewrite En0 in F. exact F.
        + unfold rclean. split; [exact SC0| exact LT0].
        + unfold zlength in *. rewrite length_map. exact IR0.
        + clear - RLO0. lia.                                                    (* [comment removed for export] *)
      - intros HARGC2. fold argv. destruct (A1F HARGC2) as (EP1 & BY1 & SL1 & P124 & SC1 & LT1 & IR1 & RLO1 & RLO1' & RHI1 & END1). split.
        + rewrite USP3 in AP1. cbn [u64s]. rewrite app_nil_r.
          replace P1 with (Z.b2z ((1 mod two64) <? (V 1%nat mod two64)) * (32768 * V 0%nat + (8 * V 1%nat + (8 * V 2%nat + (V 3%nat + (V 4%nat + (16 * V 6%nat + (4096 * V 10%nat + 8 * V 11%nat)))))) + (473 + 32 * AsanPlanCore.APC.rseq_z (kb_rseq (in_kernel inp))))); [exact AP1|].
          rewrite EP1, SBV.
          assert (L0 : Z.of_nat (length s0) = V 3%nat) by (rewrite PV3, <- En0; reflexivity).
          rewrite L0.
          assert (B1 : (1 mod two64) <? (V 1%nat mod two64) = true).
          { unfold two64. rewrite (Z.mod_small 1) by lia. rewrite (Z.mod_small (V 1%nat)) by (rewrite PV1; subst argv; lia).
            apply Z.ltb_lt. rewrite PV1. subst argv. lia. }
          rewrite B1. cbn [Z.b2z]. lia.
        + unfold astring.
          repeat match goal with |- _ /\ _ => split end; try assumption.
          * unfold F_fmt_fp_lib.zb. rewrite (zbytes_map_unsigned' (nth 1 argv [])). exact BY1.
          * destruct (arg_facts 0 argv VARGV 1) as [F _]. exact F.
          * unfold zlength in *. rewrite length_map. exact SL1.
          * destruct (arg_facts 0 argv VARGV 1) as [_ F]. exact F.
          * unfold rclean. split; [exact SC1| exact LT1].
          * unfold zlength in *. rewrite length_map. exact IR1.
          * clear - RLO1. lia. }
    (* [comment removed for export] *)
    split. { unfold RNGS. subst RNG. unfold AMain_asm.RNG0, rrng, RFMT, RBstdout. cbn [r_rlo r_rhi].
      pose proof (rng_stackside (m_vm_lazy (MX mo [])) (A0 V) V AL HP HAT) as RS. pose proof (rng_stackside_sh (m_vm_lazy (MX mo [])) (A0 V) V AL HP HAT) as RSS.
      pose proof (rng_image (m_vm_lazy (MX mo [])) (A0 V) V AL) as RI. pose proof (rng_image_sh (m_vm_lazy (MX mo [])) (A0 V) V AL) as RIS.
      unfold MainEntryBoth.ACEIL in *. fold argv. rewrite En0. rewrite Eoff0, Z.add_0_r in *.
      repeat match goal with |- _ /\ _ => split end.
      - apply RS; lia.
      - apply RS; lia.
      - apply RI; lia.
      - apply RIS; lia.
      - apply RNGFS_INIT; [exact HP| exact HAT].
      - apply RSS; rewrite !shad_div; unfold AsanEmbed.ASHOFF; div8_goal; lia.
      - replace (shad 0x10000) with 2147459072 by reflexivity. replace (shad 0x22740) with 2147468520 by reflexivity. apply RIS; lia.   (* [comment removed for export] *)
      - replace (shad 0x67d440) with 2148301448 by reflexivity. replace (shad 0x67d880) with 2148301584 by reflexivity. apply RIS; lia.   (* [comment removed for export] *)
      - intros b Hb. apply rng_empty. exact Hb.
      - apply RS; unfold zlength in *; rewrite ?length_map; lia.
      - destruct SC0 as (_ & HL0 & _). unfold hull64, Shadow.KEND in HL0.
        apply RSS; rewrite !shad_div; unfold AsanEmbed.ASHOFF; div8_goal; lia.
      - intros HARGC2. destruct (A1F HARGC2) as (EP1 & BY1 & SL1 & P124 & SC1 & LT1 & IR1 & RLO1 & RLO1' & RHI1 & END1).
        unfold MainEntryBoth.ACEIL in RLO1'. split.
        + apply RS; unfold zlength in *; rewrite ?length_map; lia.
        + destruct SC1 as (_ & HL1 & _). unfold hull64, Shadow.KEND in HL1.
          apply RSS; rewrite !shad_div; unfold AsanEmbed.ASHOFF; div8_goal; lia. }
    (* [comment removed for export] *)
    split. { pose proof (stage2_word_init V m HM) as S2W. rewrite USP3 in S2W. exact S2W. }
    exact (astg_init V m HM).
  Qed.

  (* [comment removed for export] *)
  Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv (aci AI).
  Hypothesis CI_WF : forall iv, In iv (aci AI) -> 0 <= fst iv.
  Hypothesis DMALLOC : dmalloc_stmt AI.
  Hypothesis DFREE : dfree_stmt AI.
  Hypothesis DFREEN : dfree_null_stmt AI.
  Hypothesis FUZZ : fuzz_oneA_stmt AI rng_fs.
  Hypothesis HSTRN : strnlen_a_stmt.

  Theorem adrv_closed : adrv_stmt A0.
  Proof.
    exact (adrv_of_walks AI rng_fs rng_fs_mono DRV_CI CI_WF DMALLOC DFREE DFREEN (ashenv_law_holds AI) FUZZ HSTRN A0 apat_main_extract).
  Qed.
End Handoff.

(* [comment removed for export] *)
Lemma afake_rng_init : forall A0, A0_init_stmt A0 -> rng_fs_init_stmt afake_rng A0.
Proof.
  ltac2:(KReplay.run1z (kr_t_AD_handoff ()) [] "#$2?p%1p%2p%3p'2g0000S10g000OS11pB100!s4$m!s1+2Tf0O1Q10Q!sF-4LS12g004lg005bg006CS13g0085S14f2O1g009hS15O3g00;eS16Q11g00<?S17g00<\S18Q18g00=9S19g00=VS1:g00>4S1;Q!s%Lg00>YS1<O1O1S1=!s,%>!s,%?O1!s$,S1@!s/'AO1S1Bf3g00?>S1CO1O2Q19Q1:Q1@O1S1D!sB%]S1EQ!s%?C!sv%F!s,%G!s,%HO1S1IO1S1J!s7%KO1O2!t0,>O1S1Lf3Q1H!s?':!uW=A!u:/!sv%MO1S1NO2g00@<S1Op,2rcO1!w2$AeS1Pf4Q15g00C`S1QQ!u:B!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%iK!#4>2!s$~!s$~!s$~!s$~!s$~!s$~!s$IS1R!sC?S!sC=!s$uS1TQ1:g00ERS1UQ!s%6!#=3$UQ!#?_$!sh7VQ1:!sW1!sf8!sA5!s%V!#A4%W!tN/X!t_3YO1S1Z!s:1[!sK1!s$1S1\O3S1]f1g00F7Q12g00FQS1^O2S1_Q16!s9%G1S1`Q13g00GMS1aQ1]O1Q15O3Q1^O3dO5Q14f4Q1]O2Q1Pf5Q15Q1QQ1R!vA$<O1!vI1!s%;!vF%[O1S1b!u+?cO3S1df2Q!tr'Q!tm$Q1aQ1d!th65Q1d!th%6!th'C!#Br?!s%;Z!td=!s$'!u`CbO1S1e!s`63S1ff3!uI7f!uI66Q1f!uI%7!uI'Hg00IGS1g!tQ$XO1S1hO3S1if4!s|7i!s|67Q1i!s|%8!s|'KQ!sw&W!tr%jf5!st7j!st68Q1j!st%9!#F,$IeS1kg00KWS1lg00MHS1mQ1DO1S1ng00O9S1oQ1T!#H}$!wfJU!s/4!s5+!s8%!|J&p!w:6!s$<S1qg00PjS1rQ1rQ1lQ1mQ1BO1Q1oQ!#Jn&lQ1n!s6$!#Iv'mg00R[S1sQ!#I:$tO1O2S1u!z'X!s%8U!t$$!s$SS1vO4S1wf6!x&7w!x&69Q1w!x&%:!xx$k!ue-R!uu%DQ1uQ!t#%xf7!t#7x!t#6:Q1xO2g00S9S1y!#LH%g00TjS1zg00UES1{!vNp!#3q:Y!vVE!s$CS1|Q!#N]+2Q1{!s5,!u:me!tWE!s$22S1}O2S1~p-0Q11!s%/g00UaS20g00VAS21g00VmS22g00WYS23!sI%XBS24!sW$!#Rc%2S25Q!s9&CO2S26O3Q22Q!sW$Q26!sB'HO2S27O3g00XkS28Q!sx'YWS29!s1%Z@S2:!sT$DO2S2;Q!ss%!sg%JO2!sd$ZiS2<O2!|f$20Q21!t<$6Q!sy'!tB-GO2S2=O3Q!sW%S2>!sX'!s/+!s[+!sX%IO!u0+7!s/'9!s+$!tf%LO2Q!sx%!sB/;!se'F!tr&[U!uG%\>!s=$s!#3r$2Q25O3!s$'!tc$g00\_S2?Q21O1!s@'S2@g00]?S2A!s>$g00]_S2B!t:$B!t$%^=S2CQ11f4O2f2g00^[S2DQ11O1O4f!sN&Q!sI%5O2f3Q!sD+O4S2Eg00_9S2F!s:$g00_WS2Gg00`;S2H!s;'`fS2Ig00aES2JQ2Jg00aeS2Kg00bES2LQ!sQ&Q2IQ!sG$Q!sB%iS2M!sB:cMS2N!u9%d8S2O!v>$|!v#$d[S2Pg00eBS2Q!s>$!#7J%2S2RO4g00eeS2SO7g00fE!t-7f7O6O7S2Tg00fiS2UQ2JO1Q2G!t[:gKS2V!sB7Q!u69Q!u1'goS2W!s1%hRS2X!w2$!uB%!zx$YQ!u8&<O2S2ZO3S2[!sG'qO2O3S2\Q2PQ!sk$!s+'!sl/BO2!si'!#Ck%2O3!sI'!t++=O2!yF%]!s^'t!t'%^O4Q2SO7!u>@!tF'^!sc'v!t3%PQ2[!sf&S2_O7Q!vfAQ!xv9!tIB!t@%gO2!t>$!uE%pO2S2`!u1I`!s^$!sl%hO2!s[&O7S2a!t~~V!t~&Z!tsIZ!ts-\!ts-!tpD!z<Ai5!x+-]!yO1LO2Q2`!#3f$!s8%N!#4B%iXQ2R!xF+b!tR,!v,WY!y=2c!sVB!{T%!tM'O7O8!s$'g00j?!sa,KO2S2dg00jaf0!#I?,g00kSf0f2O2!#>s$g00l?!y[%f1O3O4S2ei204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6i274__x5!s4$7i284__p!sl%8!#<F4Q1zQ1{Q1|f1O2f5O2S2fg00l^S2g!s?$8Q19Q1Df1O2S2hQ1qO2!s;$!s>%Bf3!#gg%Df4!#D{$tO2S2i!#?<%8Q2i!}q$Q2hO2S2jO2!t@'gf6!sK$f6!|2%2S2k!sB'V!s}%{f3!zY%2!w,$1Q17!tJ06!tJ+7!#i?'Lf8!s2%N!uF$3S2l!s|'D!sS&!u\$mO2S2n!ts'm!uO$f6O2O2!#mf$!s+>123!s+$4!s+$5!s+$6!s+$7!s+$8f0Q1}f=Q1HO1f=Q1K!s,%CO1!#BF+f=Q1TO1f1f3f5f8f9O;i297__arith!xq$9i2:1H!s1$:!u:3;!#K6%S2o!w1,o!we&!#Ca+O2Q!#F+'Q!#B66Q2@Q!#=_%Q2EQ!#<a%!~Y<T!~{D!#:PT!#32&[Q2YO3S2p!}D$!#8s+!#83F!#6U~:!#AV'!#6ZXc!#6ZN!#5PD!#4{Bp!#4{;Q2dQ2e!#4,$!#3y$!#3p$!#3h$!#3`$!#3X$!#3P$!#3H$!#3@;2fQ!#3&'2hQ1DO2Q!~W$!~D$!~',!v^%!~0-c!#GD$!}N$!}90D!}9s>!}9%>!}9%>!}93>Q1R!}9&6f8f:O;!}-%!}%9<!#PQ%S2q!}%,q!un%!}%0g00m8g00m[Q1?O1S2rO1S2sf?f>f0O2i2;1p!vt$;Q2sQ!#yy&n9g00nYQ2rf0O2!s}&gO3g00oCg0116g012if?g014VO3f1O2fBf@f!vN512;g016L!tb$g018BS2tg019:S2uf<Q2?Q2sO1S2vO2O1S2wf@f>O1f>f0f2O6Q1zg01:`S2xg01<FS2yQ!sJ'O2S2z!v/&>!#42'{Q1qO3Q2xQ2zg01=nS2|Q2{O1g01?YQ1qO1S2}O!xq$z!sM$yQ2tQ2uf=Q!tS%fAf?!sr%~!t+&?!t+'30!t+,~Q2|Q30O1Q2}O3!ss3>!ss'Bf@!sa%1!ss&@!ss+2!ss%!s`%31!sv$2!sv'!s9%!sY+!#V0&O3O2O2f0!t;0?!t;'CfAO!#}?&DfA!#[O'!u&'!sW'@!sW'DfB!#3V$|!sZ&B!sZ&!tU&g01AES3!sd1A!sd&S34fEf!#R:$35!sg&C!uU+6!uU05!uU$6!s~&S37!s<&!s\+!uX,S38O2f1Q33Q37Q38f0g01A`!yY$Q!tB'fCf5f6O6O4O4i2<2R!#3B$<i2=2R!#?J$=f1f0O2n211100001012!s/$00i2>1a!|j$>i2?2AL!s2$?i2@4B31!#4A$@i2A4B393!s4$Ai2B5DW!sC'Bi2C5DW!sD'Ci2D3P!sB&Di2E2P6!s2$Ei2F2P!s>%Fi2G4P!sh'Gi2H4P!sg'H!yW32!wi'6f4!vn%9!vJ%g01CVS3:g01ECg01G5f4O1f3g01HgO3S3;!#t]Q!s%MT!#Y/E!s$;2O2S3<!y%09!y%$<!{X/!uZ&Q3:Q3;Q1S!#>u$!{\&eg01J`S3=g01LXf4f3O2g01NQf6f4f2O3O2ei2I3HAT!xn$Ii2J2HP!s2$Ji2K2mo!s2$Ki2L1w!s1$Li2M1V!s1$Mg01PAQ3=f1!sn$N3A0I!s@$Ni2O2A0!s2$Oo").
Qed.
End CANSEC1.
