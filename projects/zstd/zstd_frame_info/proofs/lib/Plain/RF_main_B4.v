(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the section takes the launch values (launchT) and builds the stack bytes with build_stack_bytes' new arguments (launch auxv, entry pc, stack top, exec name, gid); main_read_all re-proved for the new block layout and for open_spec's TASK_SIZE bound on the path; the stack window's low end moved from 8,388,608 to 6,144,513 bytes below sp in its open, malloc, close and BASE steps; #[using] list of main_read_all updated). *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Namei.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP InitMem MonadX.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Common Require Import DrvAgree Startup_kit STRW_tac F_fmt_fp_lib Printf_fmts.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Plain Require Import PImg F_syscalls F_memcpy StdioFiles Startup Exit F_printf_iface Stdio_iface Stdio_kit.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Malloc Require Import MallocBlocks MallocTree MallocHINV Malloc_iface.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Plain Require Import RMallocRep RMallocTree RMalloc_iface Harness_iface RDriver_iface RDriver_facts RDriver_kit RDriver_ctx RF_main_A RF_main_B1 RF_main_B2 RF_main_B3.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Plain Require RMalloc_ifaceP.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Spec Require Import Prelim STree Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib Require Import Ubsan.RunDraw.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac ua := idtac.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].

Section CANSEC1. Context {rc : runConstT} {lx : launchT}.
Section B4.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (arg0 arg1 : list byte) (TID : Z)
            (J8 : list byte) (S4 S5 S6 S7 S8 S9 S10 S11 : word).
  Hypothesis VSP : dvalid_sp sp0 argv envp.
  Hypothesis VARGV : valid_argv argv.
  Hypothesis VENVP : valid_envp envp.
  Hypothesis EARGV : argv = [arg0; arg1].
  Hypothesis HT : 0 < TID < 4194304.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.
  Hypothesis FPR : @fprintf_diag_stmt PState.
  Hypothesis FWX : fwritex_stderr_stmt.
  Hypothesis SWF : stdio_write_flush_stmt.
  Hypothesis FWR : @fwrite_diag_stmt PState.
  Hypothesis TOW : towrite_stmt.

  Notation usp0 := (bv_unsigned sp0).
  Notation gpv := (Z_to_bv 64 0x10800).
  Notation tpv := (Z_to_bv 64 RATP).
  Notation IMGB := (build_stack_bytes L_LA pph (Z_to_bv 64 (Z.of_N p_init_pc)) sp0 L_TOP argv envp L_EXECFN uid L_GID hw draw).
  Notation LO' := (LO sp0).
  Notation BASE' := (BASE sp0 argv envp uid hw draw TID).
  Notation FRAME' mm := (MFRAME sp0 argv mm J8 S7 S6 S5 S4).
  Notation RDINV' := (RDINV sp0 argv envp uid hw draw TID J8 S4 S5 S6 S7 S8 S9 S10 S11).
  Notation RDBRK' := (RDBRK sp0 argv envp uid hw draw TID J8 S4 S5 S6 S7 S8 S9 S10 S11).
  Notation POSTLOOP' := (POSTLOOP sp0 argv envp uid hw draw TID J8 S4 S5 S6 S7 S8 S9 S10 S11).
  Ltac hyps := first [exact VSP | exact VARGV | exact VENVP | exact EARGV | exact HT | exact MALLOC | exact FREE | exact FPR | exact FWX | exact SWF | exact FWR | exact TOW].

  Notation GST pc x1 t0 t1 t2 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2 (Z_to_bv 64 2) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom psegs)).
  Notation RST pc x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 P1v len fd cap x23 t3 t4 t5 t6 F fc mm :=
    (GST pc x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 P1v) (Z_to_bv 64 len) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 PREAD_STAGE) x23 t3 t4 t5 t6 F fc mm).

  (* [comment removed for export] *)
  Definition RDONE (bufp : bptr) (content : list Z) (s : PState) (ms : machine_state) : Prop :=
    exists (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x23 : word) (F : bvmap 5 word) (fc : bv 32) (mm : mem)
           (A cap P1v fd : Z) (DATA junk : list byte) (errv : word),
      ms = RST 0x128dc x1 t0 t1 t2 (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 P1v (zlength content) fd cap x23 t3 t4 t5 t6 F fc mm
      /\ content = map bv_unsigned DATA
      /\ BUF mm s bufp A cap DATA junk
      /\ FRAME' mm /\ BASE' mm /\ rw_cells psegs mm RERRNO [C4 errv] /\ frm0 fc.

  Definition POSTB (r : rd_result) (s : PState) (ms : machine_state) : Prop :=
    match r with
    | RdExit => pat_exit 2 s ms
    | RdDone b c => RDONE b c s ms
    end.

  #[using="arg0 VSP VARGV VENVP EARGV HT MALLOC FREE FPR FWX SWF FWR TOW lx"] Lemma main_read_all : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc : bv 32) (mm : mem),
    FRAME' mm -> BASE' mm -> RHEAP (ps_init (reservedZ psegs) ATOP) [] mm -> rw_cells psegs mm RERRNO [C4 (Z_to_bv 64 0)] -> frm0 fc -> STG mm ->
    implM psegs (read_all Prog.io raw_malloc raw_free PREAD_STAGE (map bv_unsigned arg1)) (ps_init (reservedZ psegs) ATOP) POSTB
      (MS (mkR (Z_to_bv 64 0x13aec) (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2
               (Z_to_bv 64 2) (Z_to_bv 64 2) (Z_to_bv 64 2) (Z_to_bv 64 (usp0 + 8)) (Z_to_bv 64 (envp_addr sp0 argv)) a3 a4 a5 a6 a7
               (Z_to_bv 64 0x127e0) (Z_to_bv 64 (envp_addr sp0 argv)) S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
          bvmap_empty (Z_to_bv 64 0x12810) fc None mm (seg_rom psegs)).
  Proof.
    intros until mm. intros FR BA HP0 ERR FRM [sj SJ]. unfold PREAD_STAGE in SJ. pose proof PSTAGE_LEN_Z as PSTAGER.
    pose proof (sp_facts sp0 argv envp VSP) as SF. unfold LO in SF. pose proof (IMGB_len sp0 argv envp uid hw draw VSP VARGV VENVP) as IL.
    pose proof (IMGB_top sp0 argv envp uid hw draw VSP) as ITOP.
    pose proof BA as (ST & MI & RS & AUX & IMG & SE & SOF & TR). unfold LO in ST. unfold RERRNO in ERR. unfold MFRAME in FR.
    pose proof VARGV as (_ & _ & ARGLEN & NONUL & NOSL).
    (* [comment removed for export] *)
    Local Ltac2 Set LiaHints.tbl := fun () => "01<0?11137728426.99 11717058576.10213015508063.10115704864438.19215706896144.10415706896144.12615706896144.82 15706896144.99 15719527989.17116165113013.10316589818584.10316777477775.19016779509545.10217750081190.10123642450812.13523655082585.17125069614349.10225069614349.10325075858987.19125075858987.19226920848961.10226922880999.19028814044093.13628816038556.13529503543536.10129503543536.82 29778741935.103301430132.171  31701493748.1013172561356.81  32734433445.82 36795109372.82 3834053667.3   38533086748.82 40153421138.99 43355316238.13547187716018.82 47266203853.17147270447592.82 48642648111.19149364486404.99 5124057197.128 51344448708.19253575814021.13556280730512.12659308628179.1  59308628304.13659323410545.10059323410545.12759626803089.82 5973045814.190 59948673445.10361135802193.82 61249489534.1276167620902.101 62073034509.10562073034509.19362881816585.10263040254275.19263042304613.10365512798732.13566024030770.19266026193812.10466026193812.12666026193812.82 66026193812.99 66030338737.17166698233360.99 67159604881.99 6749508636.81  68158015924.171693834101.102  7849791397.103 8091679998.192 9617299244.81  9731531808.82  00000100200;00<00=00>00?00@00A00M00Q00R00S00\00a00f00j00n01201601701801J01\01m02>02G02K02Q02R02V02_02c02l03103203303403503603:03C03\03]03^03b03j04204604704804<04@04A04H04Q04Z04[04\04]04^04b04f04j04n05205605705805905:05E05I05M05N05OSSS2SF4P1LOSSSSSSS7PSTAGER2SFS2SFSSS2SF4P1LOS3FDRS3FDRS2SFS2SFS2SFS2SFSSS2SF3BR13BR45ATOPRS2SF3BR13BR45ATOPRS2SF2IL4P1LO4P1HIS2SF2IL4P1LO4P1HIS2SF4P1LOS2SFS4SLK1SS2SFS2SF4P1LOS2SFS2SF4P1LOS3FDRSSSSFS2SFS7PSTAGERS2SF3BR14LEN33BQ13BQ43BQ5SSS2K0S3BR12K1S3FDR2K0S2K1SSS2SFS2SFSS5A1LENS2SF1H2H0S2SF1H2H0FFFSS2SFS2SFS2SFS2SFS2SFS2SFSSSSS2SF4P1HI1HS2SFS2SFSS".
destruct (argv_cstring sp0 argv envp uid hw draw mm IMG (dvalid_padok _ _ _ VSP) 1 arg1 ltac:(rewrite EARGV; reflexivity) ltac:(clear -SF; OSSVerify.Proofs.zstd.zstd_frame_info.lib.Lib.LiaTuning.dmlia))
      as (P1v & slack1 & HP1 & P1LO & P1HI & STR1 & SLK1).
    pose proof (layout_bounds L_LA sp0 L_TOP argv envp L_EXECFN (dvalid_padok _ _ _ VSP)) as (LBS & _).
    pose proof (Nat2Z.is_nonneg (block_head_size (la_rseq L_LA) argv envp)). unfold hsz in LBS.
    destruct (stack_pieces sp0 argv envp uid hw draw mm IMG (dvalid_padok _ _ _ VSP)) as (_ & ARGVP & _).
    assert (A1NN : ~ In (Z_to_bv 8 0) arg1) by (rewrite EARGV in NONUL; inversion NONUL as [|? ? ? X]; inversion X; assumption).
    assert (A1LEN : Z.of_nat (length arg1) <= 131071) by (rewrite EARGV in ARGLEN; inversion ARGLEN as [|? ? ? X]; inversion X; assumption).
    assert (A1NOSL : path_has_slash arg1 = false) by (rewrite EARGV in NOSL; cbn [tl] in NOSL; inversion NOSL as [|? ? [X _]]; exact X).
    assert (STR1' : bytes_at psegs mm P1v (arg1 ++ [Z_to_bv 8 0])).
    { change (arg1 ++ Z_to_bv 8 0 :: slack1) with (arg1 ++ ([Z_to_bv 8 0] ++ slack1)) in STR1. rewrite app_assoc in STR1. apply bytes_at_app in STR1. destruct STR1 as [S1 _]. exact S1. }
    pose proof (RHEAP_ssp _ _ _ HP0) as [G1 G2]. unfold got_ssp, ssp_guard in G1, G2.
    unfold read_all. unfold implM. iprefix.
    pose proof (u64ro_read psegs mm (usp0 + 8) (argv_ptrs L_TOP argv envp L_EXECFN ++ [Z_to_bv 64 0]) 1 (Z_to_bv 64 P1v) (Z_to_bv 64 (usp0 + 16))
                  ARGVP ltac:(rewrite nth_error_app1 by (rewrite argv_ptrs_length, EARGV; cbn; lia); exact HP1) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
    zstep. clear RD. zstep. zstep. zstep.
    remember READ_FUEL as rf eqn:Erf. clear Erf.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm (ps_init (reservedZ psegs) ATOP) POSTB msx) end.
    replace (map (Z_to_bv 8) (map bv_unsigned arg1)) with arg1 by (symmetry; apply zbytes_map_unsigned').
    eapply implM_bind.
    { eapply implM_of_enode.
      eapply open_spec with (lo := usp0 - 6144513) (errv := Z_to_bv 64 0) (canary := CAN);
        [ rewrite (unsigned_lit (usp0 + -128)) by lia; exact ST
        | rewrite (unsigned_lit P1v) by lia; exact STR1'
        | unfold RATP; rewrite (unsigned_lit 187968) by lia; exact ERR
        | exact G1 | exact G2 | exact MI | reflexivity | exact A1NN | exact A1NOSL | ..].
      all: unfold RATP, F_syscalls.got_ssp, F_syscalls.ssp_guard; rewrite ?TASK_SIZE_val; rewrite ?(unsigned_lit 187968) by lia; rewrite ?(unsigned_lit (usp0 + -128)) by lia; rewrite ?(unsigned_lit P1v) by lia; lia. }
    cbv beta. intros r s' ms' [PO ->].
    destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & MUc & WMc & MI1 & ST1 & ERR1 & _ & _ & _ & FDR).
    unfold RATP in MUc, ERR1. rewrite ?(unsigned_lit 187968) in MUc by lia. rewrite ?(unsigned_lit (usp0 + -128)) in MUc by lia.
    rewrite ?(unsigned_lit (usp0 + -128)) in ST1 by lia. rewrite ?(unsigned_lit 187968) in ERR1 by lia. change (187968 + -164) with 187804 in MUc, ERR1.
    transport_after_call psegs mm m1 MUc WMc.
    replace (ret_pc (Z_to_bv 64 0x12820)) with (Z_to_bv 64 0x12820) by (symmetry; rpc).
    assert (WOKW : Forall (WOK sp0) [(usp0 + -128 - 112, usp0 + -128); (187804, 187804 + 4)]).
    { unfold WOK, LO, RERRNO. constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor]. }
    assert (HP1' : RHEAP (ps_init (reservedZ psegs) ATOP) [] m1).
    { eapply (RHEAP_munchW sp0 argv envp VSP); [exact WOKW| exact MUc| exact WMc| | exact HP0]. intros iv [<-|[<-|[]]]; cbn [fst snd]; atop_facts; intros; lia. }
    assert (BA1 : BASE' m1) by (eapply (BASE_munch sp0 argv envp uid hw draw TID VSP VARGV VENVP); [exact BA| exact WOKW| exact MUc| exact WMc| exact MI1| unfold LO; first [exact ST1| replace (usp0 - 6144513) with (usp0 + -6144513) by lia; exact ST1]]).
    clear MUc WMc BA WOKW HP0 G1 G2. try clear ST. try clear MI. try clear RS. try clear AUX. try clear IMG. try clear SE. try clear SOF. try clear TR.
    pose proof BA1 as (ST & MI & RS & AUX & IMG & SE & SOF & TR). unfold LO in ST.
    unfold implM. iprefix.
    destruct r as [e|fd]; cbn [open_ret open_errno] in *.
    - (* [comment removed for export] *)
      pose proof RS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G28 & GD0 & _).
      replace (Z_to_bv 64 (-1)) with (Z_to_bv 64 18446744073709551615) by (apply Z_to_bv_eqm; reflexivity).
      zstep. if_cases K0; zify_cond K0; try (exfalso; revert K0; clear; intros K0; rewrite ?unsigned_lit in K0 by lia; lia). clear K0.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm (ps_init (reservedZ psegs) ATOP) POSTB msx) end.
      cbn [io_diag io_S].
      eapply (fprintf_exit sp0 argv envp uid hw draw TID S8 S9 S10 S11 VSP HT FPR FWX SWF (DCannotOpen (map bv_unsigned arg1)));
        [| exact BA1| exact HP1'| reflexivity| exact FRM| intros ms'' AE; apply implM_ret; apply evt_done; exact AE].
      cbn [diag_args]. split; [reflexivity|]. exists slack1. rewrite unsigned_lit by lia.
      unfold F_fmt_fp_lib.zb. rewrite zbytes_map_unsigned'. unfold zlength. rewrite !length_map.
      split; [exact STR1|]. split; [apply map_unsigned_pos; exact A1NN|]. split; [lia|].
      split; [unfold FmtFp.INT_MAX; lia|]. split; [right; lia|]. split; [unfold GLOBALS_TOP; lia|].
      pose proof (IMGB_top sp0 argv envp uid hw draw VSP). lia.
    - (* [comment removed for export] *)
      zstep. if_cases K0; zify_cond K0; try (exfalso; rewrite ?unsigned_lit in K0 by lia; lia). clear K0.
      zstep. zstep. zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm (ps_init (reservedZ psegs) ATOP) POSTB msx) end.
      eapply implM_bind.
      { unfold rmalloc_stmt in MALLOC.
        eapply MALLOC with (lo := usp0 - 6144513) (B := usp0); try reflexivity; unfold RATP; rewrite ?(unsigned_lit 187968) by lia; rewrite ?(unsigned_lit (usp0 + -128)) by lia;
          first [ exact HP1' | exact AUX | exact ST | exact ERR1 | exact MI | unfold RMALLOC_STACK; lia | lia ]. }
      cbv beta. intros r s1 ms1 PO.
      destruct PO as (v0 & v1 & v2 & ra0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & RR).
      unfold RATP in ERR2. rewrite ?(unsigned_lit 187968) in ERR2 by lia. rewrite ?(unsigned_lit (usp0 + -128)) in ST2 by lia. rewrite ?(unsigned_lit (usp0 + -128)) in HPR by lia.
      change (187968 + -164) with 187804 in ERR2.
      replace (ret_pc (Z_to_bv 64 0x12834)) with (Z_to_bv 64 0x12834) by (symmetry; rpc).
      assert (BA2 : BASE' m2) by (eapply (BASE_heap_pres sp0 argv envp uid hw draw TID); [exact BA1| exact HPR| exact MI2| unfold LO; first [exact ST2| replace (usp0 - 6144513) with (usp0 + -6144513) by lia; exact ST2]| exact AUX2]).
      assert (FR2 : FRAME' m2) by (unfold MFRAME; eapply rheap_pres_rw_cells; [exact HPR| exact FR| left; cbn; lia]).
      assert (SJ2 : rw_cells psegs m2 122169 [CB PSTAGE_LEN sj]).
      { eapply rheap_pres_rw_cells; [exact HPR| exact SJ|]. right; left. cbn [cells_size csize Nat.add]. unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia. }
      clear FR ST MI RS AUX IMG SE SOF ERR1 TR SJ.
      pose proof BA2 as (ST & MI & RS & AUX & IMG & SE & SOF & TR). unfold LO in ST.
      unfold implM. iprefix.
      destruct r as [buf|].
      2:{ (* [comment removed for export] *)
          destruct RR as [-> HEAP2].
          pose proof RS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G28 & GD0 & _).
          zstep. if_cases K1; zify_cond K1; try (exfalso; lia). clear K1.
          zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done.
          lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s1 POSTB msx) end.
          cbn [io_diag io_S].
          eapply (fwrite_exit sp0 argv envp uid hw draw TID S8 S9 S10 S11 VSP HT FWR TOW);
            [exact BA2| exact HEAP2| rewrite SOE; reflexivity| intros ms'' AE; apply implM_ret; apply evt_done; exact AE]. }
      destruct RR as (A & junk & -> & BR & HEAP2 & BLK & HEXP).
      pose proof BR as (BR1 & BR2 & BR3 & BR4 & BR5). atop_facts.
      zstep. if_cases K1; zify_cond K1; try (exfalso; rewrite ?unsigned_lit in K1 by lia; lia). clear K1.
      (* [comment removed for export] *)
      zstep. zstep. zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s1 POSTB msx) end.
      eapply implM_bind.
      { apply (rd_loop sp0 argv envp uid hw draw arg0 arg1 TID J8 S4 S5 S6 S7 S8 S9 S10 S11 VSP VARGV VENVP EARGV HT MALLOC FREE FPR FWX SWF FWR TOW rf fd P1v); [lia| exact HP1|].
        unfold RDINV. cbn [rd_content rd_cap rd_buf zlength length Z.of_nat].
        do 17 eexists. exists bvmap_empty, fc, m2, A, [], junk, errv2, sj, 0x12848.
        split; [unfold PREAD_STAGE; reflexivity|]. split; [right; split; reflexivity|]. split; [reflexivity|].
        split; [| split; [exact SJ2| split; [exact FR2| split; [exact BA2| split; [exact ERR2| exact FRM]]]]].
        split; [exact HEAP2|]. split; [rewrite FAE; reflexivity|]. split; [rewrite SOE; reflexivity|]. split; [exact I|]. cbn [length Z.of_nat Z.sub].
        split; [replace (Z.to_nat (65536 - 0)) with (Z.to_nat 65536) by reflexivity; apply (proj2 (rw_cells_app _ _ _ [CB 0%nat []] _)); split; [| cbn [cells_size csize Nat.add]; rewrite Z.add_0_r; exact BLK] |].
        - apply rw_cells_CB0. lia.
        - unfold MAX_INPUT. split; [split; [lia| exists 16; split; [lia| reflexivity]]|]. split; [lia| exact BR]. }
      cbv beta. intros res s2 ms2 PO.
      destruct res as [|b c]; cbn [POSTLOOP] in PO.
      { apply implM_ret. apply evt_done. exact PO. }
      (* [comment removed for export] *)
      clear dependent m2.
      destruct PO as (x1 & w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & x23 & F2 & fc2 & m3 & A3 & cap3 & DATA3 & junk3 & errv3
                      & -> & HC3 & BU3 & FR3 & BA3 & ERR3 & FRM3).
      pose proof BA3 as (ST & MI & RS & AUX & IMG & SE & SOF & TR3). unfold LO in ST. unfold RERRNO in ERR3. unfold MFRAME in FR3.
      pose proof BU3 as (P3 & FA3 & SO3 & HA3 & BLK3 & CAP3 & LEN3 & BRR3).
      pose proof BRR3 as (BQ1 & BQ2 & BQ3 & BQ4 & BQ5). atop_facts.
      unfold implM. iprefix. zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s2 POSTB msx) end.
      eapply implM_bind.
      { eapply implM_of_enode.
        eapply close_spec with (lo := usp0 - 6144513) (errv := errv3); try reflexivity; unfold RATP; rewrite ?(unsigned_lit 187968) by lia; rewrite ?(unsigned_lit (usp0 + -128)) by lia;
          first [ exact ST | exact ERR3 | exact MI | lia ]. }
      cbv beta. intros r3 s3 ms3 [PO ->].
      destruct PO as (y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m4 & -> & MUc & WMc & MI4 & ST4 & ERR4).
      unfold RATP in MUc, ERR4. rewrite ?(unsigned_lit 187968) in MUc by lia. rewrite ?(unsigned_lit (usp0 + -128)) in MUc by lia.
      rewrite ?(unsigned_lit (usp0 + -128)) in ST4 by lia. rewrite ?(unsigned_lit 187968) in ERR4 by lia. change (187968 + -164) with 187804 in MUc, ERR4.
      transport_after_call psegs m3 m4 MUc WMc.
      replace (ret_pc (Z_to_bv 64 0x128dc)) with (Z_to_bv 64 0x128dc) by (symmetry; rpc).
      assert (WOKW : Forall (WOK sp0) [(usp0 + -128 - 32, usp0 + -128); (187804, 187804 + 4)]).
      { unfold WOK, LO, RERRNO. constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor]. }
      assert (P4 : RHEAP s2 [(b, A3, cap3)] m4).
      { eapply (RHEAP_munchW sp0 argv envp VSP); [exact WOKW| exact MUc| exact WMc| | exact P3]. intros iv [<-|[<-|[]]]; cbn [fst snd]; atop_facts; intros; lia. }
      assert (BA4 : BASE' m4) by (eapply (BASE_munch sp0 argv envp uid hw draw TID VSP VARGV VENVP); [exact BA3| exact WOKW| exact MUc| exact WMc| exact MI4| unfold LO; first [exact ST4| replace (usp0 - 6144513) with (usp0 + -6144513) by lia; exact ST4]]).
      apply implM_ret. apply evt_done. cbn [POSTB]. unfold RDONE.
      do 16 eexists. exists x23, F2, fc2, m4, A3, cap3, P1v, fd. exists DATA3, junk3, (close_errno r3 errv3).
      split; [reflexivity|]. split; [exact HC3|]. split; [| split; [exact FR3| split; [exact BA4| split; [exact ERR4| exact FRM3]]]].
      split; [exact P4|]. split; [exact FA3|]. split; [exact SO3|]. split; [exact HA3|]. split; [exact BLK3|]. split; [exact CAP3|]. split; [exact LEN3| exact BRR3].
  Qed. Local Ltac2 Set LiaHints.tbl := fun () => "".
End B4.
End CANSEC1.
