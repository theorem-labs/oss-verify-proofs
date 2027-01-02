(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_brk.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (10) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_brk.v, source md5
  , mover md5                                  *)
(* reloc-w5rta a39632fee8d9c3699a355121dbff4236 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_tab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.InflateFast
  ubsan_halts.Z.InffastModel ubsan_halts.Z.InffastCtx ubsan_halts.Z.InffastSafe ubsan_halts.Z.InffastMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27, FINV).
Import Z_infl_c_pure.

Local Ltac sp_c1 :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ~ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         end.
Local Ltac sp_c2 :=
  repeat match goal with
         | H : _ <> _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : _ = _ \/ _ |- _ => clear H
         | H : _ \/ _ = _ |- _ => clear H
         end.
Local Ltac sp_l0 := solve [ sp_c1; Zify.zify; xlia Lia.zchecker ].
Local Ltac sp_d1 :=
  first [ sp_l0
        | match goal with
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              lazymatch G with context [B] => lazymatch G with context [D] =>
                solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ] end end
          end
        | match goal with
          | H : _ \/ _ \/ _ |- _ => solve [ let K := fresh "spK" in destruct H as [K|[K|K]]; sp_l0 ]
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              first [ lazymatch G with context [B] => idtac end | lazymatch G with context [D] => idtac end ];
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          | H : _ \/ _ |- _ =>
              lazymatch type of H with _ <= _ \/ _ <= _ => fail | _ => idtac end;
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          end ].
Local Ltac sp_cj :=
  idtac;
  lazymatch goal with
  | |- True => exact I
  | |- _ /\ _ => split; [ sp_d1 | sp_cj ]
  | |- _ => sp_d1
  end.
Local Ltac sp_orig :=
  first [ zify_prune; (first [ zify_noeuclid; Z.euclidean_division_equations_cleanup; (xlia zchecker) | Zify.zify; (xlia zchecker) ]) | Zify.zify; (xlia zchecker) ].
Local Ltac sp_on := idtac.
Local Ltac Lia.lia ::=
  idtac;
  tryif sp_on then
    lazymatch goal with
    | |- (_ \/ _) /\ _ => solve [ sp_cj ]
    | |- _ <= _ \/ _ <= _ => solve [ sp_cj ]
    | |- _ => first [ solve [ sp_cj ]
                    | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                    | sp_orig ]
    end
  else sp_orig.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.tlia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_clear_big;
  tryif sp_on then
    lazymatch goal with
    | |- (_ \/ _) /\ _ => first [ solve [ sp_cj ] |
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_unhide; solve [ sp_cj ] ]
    | |- _ <= _ \/ _ <= _ => first [ solve [ sp_cj ] |
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_unhide; solve [ sp_cj ] ]
    | |- _ =>
    first [ solve [ sp_cj ]
          | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
          | Zify.zify; xlia Lia.zchecker
          | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_unhide;
            first [ solve [ sp_cj ]
                  | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.zify_prune_neg;
                    Zify.zify; xlia Lia.zchecker
                  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.zify_prune_plain;
                    Zify.zify; xlia Lia.zchecker
                  | Zify.zify; xlia Lia.zchecker ] ]
    end
  else first [ Zify.zify; xlia Lia.zchecker
             | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_unhide;
               first [
                 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.zify_prune_neg;
                 Zify.zify; xlia Lia.zchecker
                  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.zify_prune_plain;
                       Zify.zify; xlia Lia.zchecker
                     | Zify.zify; xlia Lia.zchecker ] ].
Ltac fs := zs; try (first [if_true | if_false]).
Ltac at_pc p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
Ltac fs_to p := repeat (tryif at_pc p then fail else fs).

Section BRK.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).

Local Ltac brk_pre HRS HT FI HSM :=
  destruct HRS as (E1 & E2 & E3 & E4 & E5 & E6);
  pose proof HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas & Fwb);
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *;
  rewrite <- E1, <- E2, <- E3, <- E4 in *; clear E1 E2 E3 E4;
  destruct FI as (Fb & Fh & Fin & Fout & Fob & Fbytes);
  destruct HSM as (GA & GT & ZS & Gc & Gwin & IN & ARRS & LAY & ZSH);
  apply (id : _ -> hide _) in Rhold;
  apply (id : _ -> hide _) in Bin; apply (id : _ -> hide _) in Bout; apply (id : _ -> hide _) in Bwin; apply (id : _ -> hide _) in CPL; apply (id : _ -> hide _) in CPD;
  apply (id : _ -> hide _) in Wnone; apply (id : _ -> hide _) in Wz; apply (id : _ -> hide _) in Whas;
  apply (id : _ -> hide _) in LAY; apply (id : _ -> hide _) in ARRS; apply (id : _ -> hide _) in Fbytes; apply (id : _ -> hide _) in Fh;
  apply (id : _ -> hide _) in IN; apply (id : _ -> hide _) in GT; apply (id : _ -> hide _) in Gc; apply (id : _ -> hide _) in Gwin;
  unfold isA, isA_cells in GA;
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS); unfold izs_call_cells, izs_priv_cells in ZS; cbn [app] in ZS.

Local Ltac brk_open XO HA XAs XLay XFr LV FRS f m0 :=
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN;
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c (f_ob f)) (f_out f) ltac:(cbn [ic_outbuf icset_outbuf]; lia)) as LOB;
  apply (f_equal Z.of_nat) in LOB;
  assert (INs : In (il_As (ix_L X), ZI_SIZE) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs))));
  pose proof (munch_refl [(il_S (ix_L X) + 48, il_S (ix_L X) + 56); (il_As (ix_L X) + 8, il_As (ix_L X) + 12)] m0) as MU;
  pose proof (wmono_refl asegs m0) as WM;
  assert (AM : forall m', munch [(il_S (ix_L X) + 48, il_S (ix_L X) + 56); (il_As (ix_L X) + 8, il_As (ix_L X) + 12)] m0 m' -> wmono asegs m0 m' -> ART RT Σ m');
  [ intros m' MU' WM'; apply (ART_of_munch RT AF Σ m0 m' _ (ix_lo X) HA (ltac:(lia)) MU' WM');
    apply wclient_cons; [| apply wclient_cons; [| apply wclient_nil]]; intros x Hx;
    [ right; right; right; left; destruct (xo_sf _ XO) as (INf & F1 & F2); exists (ix_sf X), (ix_sk X); split; [rewrite FRS; right; exact INf| lia]
    | right; right; left; exists (il_As (ix_L X)), ZI_SIZE; split; [exact INs| lia] ]
  | ];
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR; pose proof (shad_range (il_As (ix_L X)) ltac:(lia)) as SRA; unfold SHB, K_HIGH_SHADOW_hi in SR, SRA;
  destruct XLay as (S0 & S8 & SLO & STOP & SA & SHA & SHS);
  apply (id : _ -> hide _) in XFr; apply (id : _ -> hide _) in LV; apply (id : _ -> hide _) in FRS;
  zhide.

Local Ltac brk_close XO HS HA MU WM FR OUT GA GT ZS Gc Gwin IN ARRS LAY ZSH Emsg :=
  unfold hide in *; pose proof (ix_strm_apart RT AF X Σ _ XO HS HA) as (SNI & SNO);
  itr_groupsA MU WM;
  apply evt_done; unfold ff_brk_postA; do 16 eexists; split; [eapply FFXA_intro2; unfold ff_spA; first [reflexivity| f_equal; lia]|];
  split; [eapply munch_weaken; [| exact MU]; unfold sub_fp, ffWbA, ff_spA; cbn [outside]; intros x (O1 & O2 & O3 & O4 & _); split; [exact O3| split; [exact O4| exact I]]|];
  split; [exact WM|]; split; [assumption|];
  eapply ffmag_of_parts; cbn [Zg_inffast_exit.brk_s Zg_inffast_exit.brk_c];
  [ unfold isA, isA_cells; inorm; close_cells GA
  | exact GT
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells; cbn [app]; inorm; rewrite ?Emsg; close_cells ZS
  | exact Gc | exact Gwin | exact IN | exact ARRS | exact LAY | exact ZSH
  | unfold FRMA, ff_frame_cellsA, ff_spA in *; first [exact FR| eapply rw_cells_transport; [exact FR| exact MU| exact WM| cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ app length disjoint_from]; lia]]
  | unfold FOUT; eapply u8arr_transport; [exact OUT| exact MU| exact WM| rewrite Z_infl_defs.iout_bytes_length by lia; cbn [disjoint_from]; slia]
  | assumption ].

Lemma ff_brk1A : forall f here g v0 v24 v48 v56 (x1 x6 x10 x11 x15 x16 x21 : word) (m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  FFMsA X s c m -> FRMA X s c r sv v0 v24 v48 v56 m -> FOUT X c (f_ob f) (f_out f) m -> mem_inv asegs m ->
  imsg_ptr haII g = 0x24e80 ->
  evt asegs (ff_brk_postA X s c r sv F fc f (if negb (Z.land (code_op here) 32 =? 0) then Some (TYPE, None) else Some (BAD, Some g)) m)
    (FFLA X s c r F fc f PA_FF_BRK1 x1 x6 x10 x11 (wz (code_op here)) x15 x16 x21 m).
Proof.
  intros f here g v0 v24 v48 v56 x1 x6 x10 x11 x15 x16 x21 m XO HS HA HRS HT FI HSM FR OUT MI Emsg.
  brk_pre HRS HT FI HSM. ix_open XO. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). pose proof HS as (LV & FRS & SP0).
  Local Ltac sp_on ::= fail. brk_open XO HA XAs XLay XFr LV FRS f m. Local Ltac sp_on ::= idtac.
  apply (id : _ -> hide _) in FR. apply (id : _ -> hide _) in OUT.
  pose proof (code_op_range here) as ROP.
  unfold FFLA, PA_FF_BRK1, ff_spA. zs. zs. br_cases K.
  -
    replace (Z.land (code_op here) 32 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    fs_to 0xa7038.
    brk_close XO HS HA MU WM FR OUT GA GT ZS Gc Gwin IN ARRS LAY ZSH Emsg.
  -
    replace (Z.land (code_op here) 32 =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb].
Local Ltac sp_on ::= fail.
    fs_to 0xa7038.
Local Ltac sp_on ::= idtac.
    brk_close XO HS HA MU WM FR OUT GA GT ZS Gc Gwin IN ARRS LAY ZSH Emsg.
Qed.

Lemma ff_brk2A : forall f g v0 v24 (x1 x6 x8 x10 x11 x13 x15 x16 x21 : word) (m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  FFMsA X s c m -> FRMA X s c r sv v0 v24 (wz (Z.shiftr (il_S (ix_L X) + 32) 3 + SHB)) (wz (il_S (ix_L X) + 24)) m ->
  FOUT X c (f_ob f) (f_out f) m -> mem_inv asegs m ->
  imsg_ptr haII g = 0x24e40 ->
  evt asegs (ff_brk_postA X s c r sv F fc f (Some (BAD, Some g)) m)
    (FFDA X s c r F fc f PA_FF_BRK2 x1 x6 x8 x10 x11 x13 x15 x16 (wz (Z.shiftr (il_S (ix_L X)) 3 + SHB)) x21 m).
Proof.
  intros f g v0 v24 x1 x6 x8 x10 x11 x13 x15 x16 x21 m XO HS HA HRS HT FI HSM FR OUT MI Emsg.
  brk_pre HRS HT FI HSM. ix_open XO. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). pose proof HS as (LV & FRS & SP0).
  Local Ltac sp_on ::= fail. brk_open XO HA XAs XLay XFr LV FRS f m. Local Ltac sp_on ::= idtac.
  apply (id : _ -> hide _) in OUT. unfold FRMA, ff_frame_cellsA in FR.
  unfold FFDA, PA_FF_BRK2, ff_spA in *.
Local Ltac sp_on ::= fail.
  fs_to 0xa7038.
Local Ltac sp_on ::= idtac.
  apply (id : _ -> hide _) in FR.
  brk_close XO HS HA MU WM FR OUT GA GT ZS Gc Gwin IN ARRS LAY ZSH Emsg.
Qed.

Lemma ff_brk3A : forall f g v0 (x1 x6 x8 x10 x11 x13 x15 x16 x18 x21 : word) (m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  FFMsA X s c m ->
  FRMA X s c r sv v0 (wz (Z.shiftr (il_S (ix_L X)) 3 + SHB)) (wz (Z.shiftr (il_S (ix_L X) + 32) 3 + SHB)) (wz (il_S (ix_L X) + 24)) m ->
  FOUT X c (f_ob f) (f_out f) m -> mem_inv asegs m ->
  imsg_ptr haII g = 0x24e00 ->
  evt asegs (ff_brk_postA X s c r sv F fc f (Some (BAD, Some g)) m)
    (FFDA X s c r F fc f PA_FF_BRK3 x1 x6 x8 x10 x11 x13 x15 x16 x18 x21 m).
Proof.
  intros f g v0 x1 x6 x8 x10 x11 x13 x15 x16 x18 x21 m XO HS HA HRS HT FI HSM FR OUT MI Emsg.
  brk_pre HRS HT FI HSM. ix_open XO. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). pose proof HS as (LV & FRS & SP0).
  Local Ltac sp_on ::= fail. brk_open XO HA XAs XLay XFr LV FRS f m. Local Ltac sp_on ::= idtac.
  apply (id : _ -> hide _) in OUT. unfold FRMA, ff_frame_cellsA in FR.
  unfold FFDA, PA_FF_BRK3, ff_spA in *.
Local Ltac sp_on ::= fail.
  fs_to 0xa7038.
Local Ltac sp_on ::= idtac.
  apply (id : _ -> hide _) in FR.
  brk_close XO HS HA MU WM FR OUT GA GT ZS Gc Gwin IN ARRS LAY ZSH Emsg.
Qed.
End BRK.
