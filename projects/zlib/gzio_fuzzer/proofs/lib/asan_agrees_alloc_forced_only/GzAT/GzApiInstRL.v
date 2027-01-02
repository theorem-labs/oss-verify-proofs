(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow RT_iface RT_rep RT_artfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require D_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RT_iclifts RT_stackmalloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzContractsA GzLibContractsA GzReadContractsA RtCalleesA
  GzReadCallsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require ArtIsn ArtIsnSn I_rtaGz IcptSnA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import PGzlookOkA PGzgetcOkA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require PGzeofA PGzavailA PGzfetchA PGzdirectA PGzungetcOkA PGzgetsOkA
  PGzgetsOk2A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import GzWriteCallsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzC3A Require ISn ISnBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzIA Require Import IA_Calls IA_CallsReset.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst Require GzIInit2AL GzZriAResetL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFileA Require ReadEofA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAS Require PGztellA PGzbufferA PGzerrorA PGzoffsetA PGzclearerrA PGzrewindA
  PGzseekA PGz_readA3 PGz_readA4 PGzreadA PGzfreadA PGz_errorA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst Require Import GzEnvA GzObsA GzZrdA GzZriAL GzFkA GzStackA GzCalleesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst Require GzLseekA GzCCalleesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzErrno14A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require HandoffImage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require RT_state RT_malcore_stmt RT_refillstmt RT_sys_stmt RT_sys_fixed
  RT_sys_grant RT_sys_madvise RT_sys_munmap RT_refill RT_contracts RT_malsec RT_freestmt RT_drain_ldefs RT_drain_istmt
  RT_drain_fin RT_freeFin RT_dsec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** errno's cell (4 bytes at TP_A - 164) is a client static: one of CLIENT_STATIC's ranges holds it, clear of
    RT_STATIC and of the lib's cells (D_libiface.LIB_FP, gclientA's clause since ENV_LIB (a'))
. *)
Local Ltac st_range pick :=
  eexists _, _; split; [unfold CLIENT_STATIC; cbn [In]; pick|];
  unfold D_defs.TP_A; split; [lia|]; split; [lia|];
  let x := fresh "x" in let Hx := fresh "Hx" in let Hin := fresh "Hin" in
  split;
  intros x Hx (? & ? & Hin & ?); cbv [RT_STATIC D_libiface.LIB_FP] in Hin; cbn [In] in Hin;
  repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; lia|]); destruct Hin.

Lemma gA_cl_errnoR : forall c s sp, gclientA c s sp (D_defs.TP_A - 164) 4.
Proof.
  intros c s sp. right; left.
  first [ st_range ltac:(left; reflexivity) | st_range ltac:(right; left; reflexivity)
        | st_range ltac:(do 2 right; left; reflexivity) | st_range ltac:(do 3 right; left; reflexivity)
        | st_range ltac:(do 4 right; left; reflexivity) | st_range ltac:(do 5 right; left; reflexivity) ].
Qed.

(** GzA/GzErrno14A's two laws at the instance.  errno's cell lies
    in the image's writable static TLS block ([HandoffImage.seg_rw_errno]), so it is a 4-byte cell in every memory;
    at [tp = TP_A] it lies below [lo] (genvA: [SEGTOP_A <= lo]) and apart from every owned block (outside the image,
    [owned_ok]); a write to it and to the free stack and the owned blocks keeps [genvA] (the lib's cells are not
    errno's, [lib_errno_out]) and frames the caller with errno's cell alone. *)
Lemma gA_errno_cellA_any : forall m : word -> option byte, errno_cellA m.
Proof.
  intros m. destruct (HandoffImage.seg_rw_ok_sound asegs D_defs.ERRNO_A 4 HandoffImage.seg_rw_errno m) as [Wr St].
  destruct (HandoffImage.stk_bytes asegs m D_defs.ERRNO_A 4 St) as (bs & Hl & Hb).
  destruct (HandoffImage.cells_c4_of asegs m D_defs.ERRNO_A bs Hl Hb) as (v & Hc).
  exists v. assert (E : TP_A - 164 = D_defs.ERRNO_A) by reflexivity. rewrite E. split; [exact Hc| exact Wr].
Qed.

Lemma gA_errno_cell_lawA : errno_cell_lawA gaddr genvA.
Proof.
  intros c s m O sp tp lo E Htp.
  pose proof E as (_ & _ & LOI & _ & _ & _ & OW & _).
  assert (ETP : bv_unsigned tp = TP_A) by (rewrite Htp; apply unsigned_lit; unfold TP_A; lia).
  rewrite ETP. split; [exact (gA_errno_cellA_any m)|]. split; [unfold TP_A; lia|].
  split; [unfold TP_A, SEGTOP_A in *; lia|].
  eapply Forall_impl; [| exact OW]. intros iv (_ & _ & _ & Hio & _). unfold TP_A, SEGTOP_A in *. lia.
Qed.

Lemma gA_errno_write_lawA : errno_write_lawA gaddr genvA gframeA.
Proof.
  intros c s m m' O sp sp' tp lo E Htp Hsp MU WM MI' _.
  assert (ETP : bv_unsigned tp = TP_A) by (rewrite Htp; apply unsigned_lit; unfold TP_A; lia).
  rewrite ETP in MU |- *.
  pose proof E as (ST & LOSP & LOI & SPU & MI & GF & OW & CL & CF & ND & HD & SH & W & N & PS & CO & FO & LB).
  split.
  - destruct (stk_split asegs m lo (bv_unsigned sp') (bv_unsigned sp) ST ltac:(lia)) as [ST1 _].
    assert (LB' : L_libA.LIB_A m').
    { apply (lib_munchA m m' _ LB MU). intros x Hx. pose proof (lib_rangeA x Hx) as R.
      pose proof (lib_errno_out x Hx) as RE. unfold ERRNO_IV in RE. cbn [outside fst snd] in RE |- *.
      split; [lia|]. split; [destruct RE as [RE _]; lia|].
      apply outside_of_forallA. intros iv Hiv. rewrite Forall_forall in OW. destruct (OW iv Hiv) as (_ & _ & _ & H & _).
      lia. }
    split; [exact (stk_wmono_A _ _ _ _ ST1 WM)|]. split; [lia|]. split; [exact LOI|]. split; [lia|].
    split; [exact MI'|]. split; [exact GF|]. split; [exact OW|]. split; [exact CL|]. split; [exact CF|].
    split; [exact ND|]. split; [exact HD|]. split; [exact SH|]. split; [exact W|]. split; [exact N|].
    split; [exact PS|]. split; [exact CO|]. split; [exact FO | exact LB'].
  - split; [| split; [reflexivity | split; [reflexivity | apply ghost_keep_refl]]].
    intros a Ha Hk Ho. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. cbn [outside] in Ho |- *. split.
    + intros [H1 H2]. pose proof (keptA_below c s m O sp tp lo a E Hk H2). lia.
    + split; [exact (proj1 Ho)| exact (keptA_owned c s m O sp tp lo a E Hk)].
Qed.

(** The runtime contracts at RTA, closed: [RCA] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v,
    the same term as GzADrv/RcaEqW's [RCA_eq].  Stated here so that this file imports neither projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v
    (forced-only) nor RcaEqW (laid in the equivalence stage only): it builds in both stages. *)
Module RcaR.
Import RT_state RT_malcore_stmt RT_refillstmt RT_sys_stmt RT_sys_fixed RT_sys_grant RT_sys_madvise RT_sys_munmap
  RT_refill RT_contracts RT_malsec RT_freestmt RT_drain_ldefs RT_drain_istmt RT_drain_fin RT_freeFin RT_dsec.
Definition RCA : rt_contracts RTA :=
  rta_contracts (refill_ok fixed_commit_ok) (mal_core_sec grant_node_ok fixed_commit_pab_ok)
    (rta_free (drain_ok fixed_commit_ok ((fun MN AN p HOK => item_sec_ok p MN AN HOK) munmap_ok madvise_ok))
       fixed_commit_ok).
End RcaR.

Section ApiInstRL.
Context {DS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Ceiling -> Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : Ceiling -> DS -> M GSt Z.
Variable i_init2 : Ceiling -> M GSt (gptr + Z).
Variable i_inflate : gptr -> list Z -> Z -> M GSt (gptr * Z * list Z * Z * option (list Z)).   (* [gzat14] GzOps gi_inflate is monadic at the 1.4 model *)
Variable i_reset : gptr -> gptr.
Variable i_end : Ceiling -> gptr -> M GSt Z.
Variable gfuel : nat.
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variable dinv : deflate_state -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : gptr -> Z).
Variable cstack_of : gz_callee -> Z.
Variable xs : gz_xcA -> Z.
Variables (crC crK : Z) (crphi : DS -> Z).
Variable CE : Ceiling.

Local Notation GOPSC := (@gzops CE DS gptr strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
                           (i_init2 CE) i_inflate i_reset (i_end CE)).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstack_of xs).

(** The credit terms' signs (S2's refund form; gzseek's charge). *)
Hypothesis HC : 0 <= crC.
Hypothesis HKC : 0 <= crK.

(** lseek and free at the instance. *)
Lemma gA_lseek_instR : lseek_cspecA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof. eapply GzLseekA.gA_lseek_cspecA; first [ exact rta_art_facts | (intros; reflexivity) | reflexivity ]. Qed.

Lemma gA_free_instR : free_specA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof.
  eapply gA_free_specA;
    first [ exact rta_art_facts | exact (rc_free _ RcaR.RCA) | (intros; reflexivity) | reflexivity ].
Qed.

(** A stack fact: the caller's budget unfolded one level (GzStackA's frA over leafA and its callees' budgets). *)
Local Ltac stk :=
  cbn [gstkA];
  match goal with |- _ <= ?h _ _ => unfold h end; unfold frA, lmaxA; cbn [fold_right];
  pose proof (leafA_rt cstack_of xs);
  repeat match goal with
         | |- context [cstack_of ?c] =>
             lazymatch goal with
             | _ : cstack_of c <= leafA cstack_of xs |- _ => fail
             | _ => pose proof (leafA_cs cstack_of xs c)
             end
         | |- context [xs ?x] =>
             lazymatch goal with
             | _ : xs x <= leafA cstack_of xs |- _ => fail
             | _ => pose proof (leafA_xs cstack_of xs x)
             end
         end;
  lia.

(** The arithmetic facts: pc (computation), stack ([stk]), fake-frame / credit / live counts at the tables.  A table
    row is closed: when [cbn] stops at a named constant of the table (lia then sees an atom), it is decided by
    computation. *)
Local Ltac ri_arith :=
  lazymatch goal with
  | |- _ /\ _ => split; ri_arith
  | |- _ = _ => reflexivity
  | |- (_ <= _)%nat => first [ (cbn; lia) | (apply Nat.leb_le; vm_compute; reflexivity) ]
  | |- _ <= _ => first [ stk | (cbn; lia) | (apply Z.leb_le; vm_compute; reflexivity) ]
  end.

(** 1.4: the errno laws, by the goal's head only (an [exact] tried against every goal would make the unifier
    unfold the A statements). *)
Local Ltac errno_close :=
  lazymatch goal with
  | |- errno_cell_lawA _ _ => exact gA_errno_cell_lawA
  | |- errno_write_lawA _ _ _ => exact gA_errno_write_lawA
  end.

Local Ltac ri_close :=
  first [ exact gA_lseek_instR | exact gA_free_instR | exact gA_env_laws | exact gA_client_laws
        | exact (gA_zrd_keep gaddr dx ds dw dp dh db dinv) | exact gA_zriL_keep
        | exact (gA_zrd_framed gaddr dx ds dw dp dh db dinv) | exact gA_zriL_framed
        | exact rta_art_facts | exact gA_nstep_obs | exact gA_owned_align8 | exact gA_rd_frame | exact gA_client_keep
        | exact gA_cl_errnoR | errno_close | exact HC | exact HKC
        | apply gA_law_A_client | apply gA_law_A_keep
        | ri_arith | (intros; reflexivity) | lia ].

(** ** The leaves *)
Theorem gA_gztell_inst : gztell_stmtA GOPSC gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGztellA.gztell_okA with (client := gclientA); ri_close. Qed.

Theorem gA_gzeof_inst : gzeof_stmtA GOPSC gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzeofA.gzeof_okA with (client := gclientA); ri_close. Qed.

Theorem gA_gzbuffer_inst : gzbuffer_stmtA GOPSC gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzbufferA.gzbuffer_okA with (client := gclientA); ri_close. Qed.

Theorem gA_gzerror_inst : gzerror_stmtA GOPSC gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA gclientA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzerrorA.gzerror_okA; ri_close. Qed.

(** ** lseek and free *)
Theorem gA_gzoffset_inst : gzoffset_stmtA GOPSC gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzoffsetA.gzoffset_okA with (client := gclientA) (cpc_of := cpcA) (cstack_of := cstack_of); ri_close. Qed.

Theorem gA_gzclearerr_inst : gzclearerr_stmtA GOPSC gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  eapply PGzclearerrA.gzclearerr_okA with (client := gclientA) (cpc_of := cpcA) (cstack_of := cstack_of); ri_close.
Qed.

Theorem gA_gzrewind_x_inst : gzrewind_x_stmtA GOPSC gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  eapply PGzrewindA.gzrewind_x_okA with (client := gclientA) (cpc_of := cpcA) (cstack_of := cstack_of); ri_close.
Qed.

Theorem gA_gzrewind_inst : gzrewind_stmtA GOPSC gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  eapply PGzrewindA.gzrewind_okA with (client := gclientA) (cpc_of := cpcA) (cstack_of := cstack_of); ri_close.
Qed.

Theorem gA_gzseek_inst : gzseek_stmtA GOPSC gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi.
Proof. eapply PGzseekA.gzseek_okA with (client := gclientA); first [ exact gA_gzrewind_x_inst | ri_close ]. Qed.

(** ** The gz_read chain: read, gz_avail, gz_look (inflateInit2_), gz_fetch, gz_read *)

(** The instance's inflateInit2_ is GzI/IInstance's (the light model: the state block from malloc, nothing else;
    PlainE0/GzInst/GzModelsL's [gm_i_init2]), and that call's leaf budget (GzStackA's [xs XAInflateInit2_])
    covers its two frames (inflateInit2_'s 112 bytes, inflateReset's 144) and malloc's. *)
Hypothesis GINITL : gi_init2 GOPSC = IInstance.gi_init2_of (gmalloc GOPSC).
Hypothesis ITIN : i_tin = @IInstance.i_tin gptr.
Hypothesis ITOUT : i_tout = @IInstance.i_tout gptr.
Hypothesis STKI : 256 + RT_STACK <= xs XAInflateInit2_ /\ 112 + cstack_of CMalloc <= xs XAInflateInit2_.
(** inflateReset's budget (its 144-byte frame and the runtime's memset below it,
    GzAInst/GzZriAReset's STK_RESET); at the instance's table xsA every callee has ZA_STACK = 0x20000. *)
Hypothesis STKR : 144 + RT_STACK <= xs XAInflateReset.
(** gz_look's credit row: its two mallocs and inflateInit2_'s state within its table entry (false at cr_pcr,
    which gives gz_look 0: the table issue of HRES / HRESI). *)
Hypothesis CR_LOOK : 2 * 134217728 + mcost GIA_STATE_SIZE + cr_pcr FGz_avail <= cr_pcr FGz_look.

Lemma gA_malloc_instR : malloc_specA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof.
  eapply gA_malloc_specA;
    first [ exact rta_art_facts | exact (rc_malloc _ RcaR.RCA) | exact ArtIsn.rta_live_shadow
          | (intros; reflexivity) | reflexivity ].
Qed.

Lemma gA_read_eof_instR : read_eof_specA GOPSC (xs XARead) gaddr genvA gframeA clA_live clA_frames RTA gnstepA rd_eof.
Proof.
  eapply ReadEofA.read_eof_specA_ok; first [ exact rta_art_facts | exact I_rtaGz.rta_read_heap_any | (intros; reflexivity) ].
Qed.

Lemma gA_iinit2_instR : iinit2_specA GOPSC (xs XAInflateInit2_) gaddr zriL i_tin i_tout IInstance.iblocks genvA gframeA
  clA_live clA_frames RTA gnstepA.
Proof.
  rewrite ITIN, ITOUT.
  eapply (GzIInit2AL.iinit2_specA_ok14L (DS := DS) (Cl := gclA) GOPSC genvA gframeA gclientA clA_live clA_frames RTA
            rta_art_facts gnstepA gA_nstep_obs cpcA cstack_of);
    first [ exact GINITL | exact STKI | exact rta_asan_memset | exact gA_malloc_instR | ri_close ].
Qed.

(** The read texts' [Hiblen] (gz_decomp's, gz_read's, gzungetc's, gzgets'): IInstance.iblocks is one block. *)
Lemma gA_iblocks_len5 : forall i : gptr, (length (IInstance.iblocks i) <= 5)%nat.
Proof. intros i. unfold IInstance.iblocks. cbn [length]. lia. Qed.

(** inflateReset's call contract at the instance (1.4's gz_look calls inflateReset at
    0xa438c; PGzlookOkA's [IRESETA]), from GzAInst/GzZriAReset's [ireset_specA_okA] (the general reset
    walks GzIA/IR14_WW / IR14_ResetW at gzio's image; the light edition GzAInst/GzZriAResetL's
    [ireset_specA_okAL]).  Its one model premise: the light instance's inflate reset is the identity ([GIRESETL];
    PlainE0/GzInst/GzModelsL's [gm_i_reset]). *)
Hypothesis GIRESETL : forall i, gi_reset GOPSC i = i.

Lemma gA_ireset_instR : ireset_specA GOPSC (xs XAInflateReset) gaddr zriL i_tin i_tout IInstance.iblocks genvA gframeA
  clA_live clA_frames RTA gnstepA.
Proof.
  rewrite ITIN, ITOUT.
  eapply (GzZriAResetL.ireset_specA_okAL GOPSC);
    first [ exact GIRESETL | exact STKR | exact rta_asan_memset | exact rta_art_facts | exact gA_env_laws
          | exact gA_owned_align8 | apply gA_law_A_keep | (intros; reflexivity) ].
Qed.

Local Ltac rd_one :=
  lazymatch goal with
  | |- context [ireset_specA] => exact gA_ireset_instR
  | |- _ =>
  first [ exact GINITL | exact STKI | exact CR_LOOK | exact gA_malloc_instR | exact gA_read_eof_instR
        | exact gA_iinit2_instR | exact gA_iblocks_len5
        | exact rta_asan_memset | exact rta_asan_memcpy | exact gA_client_sp | exact gA_heap_below
        | exact (stack_malloc_contract_fc_of RTA 0 rta_stack_malloc_0)
        | exact (fun Σ m f k H Hin => af_frames_wr RTA rta_art_facts Σ m f k H Hin)
        | (apply gA_gfresh_specA; intros; reflexivity)
        | ri_close ]
  end.
Local Ltac rd_close := repeat (lazymatch goal with |- _ /\ _ => split end); rd_one.


(** gz_error's credit row (the new message's malloc; false at cr_pcr, which gives gz_error 0) and the leaf budgets
    its proof reads: every C callee's is not negative, and snprintf's covers the interceptor's depth. *)
Hypothesis CR_ERR : mcost 1 <= cr_pcr FGz_error.
Hypothesis CSTK0 : forall cf, 0 <= cstack_of cf.
Hypothesis STKSN : ISn.ISN_DEPTH + 64 <= cstack_of CSnprintf.

Lemma gA_strlen_instR : strlen_cspecA gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof. eapply GzCCalleesA.gA_strlen_cspecA; first [ exact rta_art_facts | exact rta_strlen | reflexivity ]. Qed.

Lemma gA_snprintf3_instR : IcptSnA.snprintf3_cspecA gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof.
  eapply ISnBr.snprintf3_okA with (client := gclientA);
    first [ exact rta_art_facts | exact I_rtaGz.rta_shw_g | exact ArtIsn.rta_live_shadow
          | exact ArtIsnSn.rta_sn_consts | exact gA_env_laws | exact gA_owned_nodup | exact gA_owned_align8
          | exact STKSN | reflexivity ].
Qed.

(** A literal with an ACC_LITS row, inside the image, is one the runtime keeps addressable. *)
Lemma gA_lit : forall P n, In (P, n) ACC_LITS -> 2 ^ 16 <= P -> P + n <= SEGTOP_A -> ro_litA RTA P n.
Proof.
  intros P n Hin HP Hn. unfold ro_litA. split; [lia|]. split; [exact Hn|].
  intros Σ0 m0 HA0. pose proof (af_acc_lits RTA rta_art_facts Σ0 m0 HA0) as H. rewrite Forall_forall in H.
  exact (H (P, n) Hin).
Qed.

Local Ltac lit1 := apply gA_lit; [unfold ACC_LITS; repeat (first [left; reflexivity | right]) | lia
                                 | unfold SEGTOP_A; lia].

Lemma gA_gz_error_instR : gz_error_stmtA GOPSC gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr
  cr_pcr lv_pd.
Proof.
  eapply PGz_errorA.gz_error_okA with (client := gclientA) (cpc_of := cpcA) (cstack_of := cstack_of);
    first [ exact CR_ERR | exact CSTK0 | exact gA_strlen_instR | exact gA_snprintf3_instR | (split; lit1)
          | rd_close ].
Qed.

Lemma gA_gz_avail_instR : gz_avail_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzavailA.gz_avail_okA with (client := gclientA) (read_stack := xs XARead); rd_close. Qed.

Lemma gA_gz_avail2_instR : gz_avail_stmt2A GOPSC gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr.
Proof.
  eapply PGzavailA.gz_avail_ok2A with (client := gclientA) (read_stack := xs XARead); rd_close.
Qed.

(** 1.4: gz_decomp (gz_fetch's GZIP arm, gz_read's direct arm) at the instance: gz_avail in its D form
    ([PGzavailA.gz_avail_ok_atD] at gz_avail's table entries) and gz_error.  Each callee by the goal's head (an exact
    tried against a near-twin statement makes the unifier unfold both, past a 32 GB memory cap). *)
Lemma gA_gz_decomp_instR : gz_decomp_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  eapply PGzdecompA.gz_decomp_okA with (client := gclientA);
    lazymatch goal with
    | |- context [gz_error_stmtA] => exact gA_gz_error_instR
    | |- context [PGzavailA.gz_avail_stmtAD] =>
        eapply PGzavailA.gz_avail_ok_atD with (client := gclientA) (read_stack := xs XARead); rd_close
    | |- _ => first [ rd_close | (intros; cbn; lia) ]
    end.
Qed.

(** each goal by its closer; a goal that does not close is printed (OPEN-GOAL) and the proof then
    fails at [all: fail] (with every goal closed, [all: fail] meets no goal).  The callers pass their closer thunked
    ([ltac:(idtac; ...)]): a [lazymatch goal] in argument position would run before [gclose].  [gclose] wraps
    the closer in no timeout, so the proof does not depend on the machine's
    speed. *)
Local Ltac gclose tac :=
  first [ tac | (idtac "OPEN-GOAL:"; match goal with |- ?G => idtac G end) ].

Lemma gA_gz_look_instR : gz_look_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  eapply PGzlookOkA.gz_look_okA with (client := gclientA) (cpc_of := cpcA) (cstack_of := cstack_of)
    (init2_stack := xs XAInflateInit2_) (reset_stack := xs XAInflateReset).
  all: gclose ltac:(idtac; lazymatch goal with
    | |- context [gz_avail_stmtA] => exact gA_gz_avail_instR
    | |- _ => first [ rd_close | (intros; cbn; lia) ]
    end).
  all: fail.
Qed.

Lemma gA_gz_look2_instR : gz_look_stmt2A GOPSC gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr.
Proof.
  eapply PGzlookOkA.gz_look_ok2A with (client := gclientA) (cpc_of := cpcA) (cstack_of := cstack_of)
    (init2_stack := xs XAInflateInit2_) (reset_stack := xs XAInflateReset) (cr_of := cr_pcr) (lv_of := lv_pd).
  all: gclose ltac:(idtac; lazymatch goal with
    | |- context [gz_avail_stmt2A] => exact gA_gz_avail2_instR
    | |- _ => first [ rd_close | (intros; cbn; lia) ]
    end).
  all: fail.
Qed.

Lemma gA_gz_fetch_instR : gz_fetch_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  eapply PGzfetchA.gz_fetch_okA with (client := gclientA).
  all: gclose ltac:(idtac; lazymatch goal with
    | |- context [gz_look_stmtA] => exact gA_gz_look_instR
    | |- context [gz_decomp_stmtA] => exact gA_gz_decomp_instR
    | |- _ => first [ rd_close | (intros; cbn; lia) ]
    end).
  all: fail.
Qed.

Lemma gA_gz_fetch2_instR : gz_fetch_stmt2A GOPSC gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr.
Proof.
  eapply PGzfetchA.gz_fetch_ok2A with (client := gclientA) (cr_of := cr_pcr) (lv_of := lv_pd).
  all: gclose ltac:(idtac; lazymatch goal with
    | |- context [gz_look_stmt2A] => exact gA_gz_look2_instR
    | |- context [gz_look_stmtA] => exact gA_gz_look_instR
    | |- _ => first [ rd_close | (intros; cbn; lia) ]
    end).
  all: fail.
Qed.

(** 1.4: A2's E form of gz_fetch's contract (its 0 comes with eof set), which the skip loops of gzungetc,
    gzgets and gz_read take. *)
Lemma gA_gz_fetchE_instR : PGzfetchA.gz_fetch_stmtAE GOPSC gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  eapply PGzfetchA.gz_fetch_okAE with (client := gclientA).
  all: gclose ltac:(idtac; lazymatch goal with
    | |- context [gz_look_stmtA] => exact gA_gz_look_instR
    | |- context [gz_decomp_stmtA] => exact gA_gz_decomp_instR
    | |- _ => first [ rd_close | (intros; cbn; lia) ]
    end).
  all: fail.
Qed.

(** 1.4: every callee instance by the goal's head (see [gA_gz_decomp_instR]); the interceptor facts of
    gz_read and gzgets, and a stream's block count, as the rest. *)
Local Ltac rf_close :=
  lazymatch goal with
  | |- context [PGzfetchA.gz_fetch_stmtAE] => exact gA_gz_fetchE_instR
  | |- context [gz_fetch_stmtA] => exact gA_gz_fetch_instR
  | |- context [gz_fetch_stmt2A] => exact gA_gz_fetch2_instR
  | |- context [gz_look_stmtA] => exact gA_gz_look_instR
  | |- context [gz_look_stmt2A] => exact gA_gz_look2_instR
  | |- context [gz_decomp_stmtA] => exact gA_gz_decomp_instR
  | |- context [gz_error_stmtA] => exact gA_gz_error_instR
  | |- _ => first [ exact (PGzgetsOkA.ggA_memcpy_fc_of RTA e_asan_memcpy rta_asan_memcpy)
                  | exact (PGzgetsOkA.ggA_memchr_fc_of RTA rta_memchr)
                  | rd_close | (intros; cbn; lia) ]
  end.

Lemma gA_gz_read_instR : gz_read_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGz_readA3.gz_read_okA. all: gclose ltac:(idtac; rf_close). all: fail. Qed.

Lemma gA_gz_read0_instR : gz_read0_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGz_readA4.gz_read0_okA with (client := gclientA). all: gclose ltac:(idtac; rf_close). all: fail. Qed.

Local Ltac rr_close :=
  lazymatch goal with
  | |- context [gz_read_stmtA] => exact gA_gz_read_instR
  | |- context [gz_read0_stmtA] => exact gA_gz_read0_instR
  | |- _ => rf_close
  end.

Theorem gA_gzread_inst : gzread_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzreadA.gzread_okA. all: gclose ltac:(idtac; rr_close). all: fail. Qed.

Theorem gA_gzfread_inst : gzfread_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzfreadA.gzfread_okA. all: gclose ltac:(idtac; rr_close). all: fail. Qed.

Theorem gA_gzgetc_inst : gzgetc_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzgetcOkA.gzgetc_okA with (client := gclientA). all: gclose ltac:(idtac; rr_close). all: fail. Qed.

Theorem gA_gzgetc__inst : gzgetc__stmtA GOPSC gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzgetcOkA.gzgetc__okA with (client := gclientA). all: gclose ltac:(idtac; rr_close). all: fail. Qed.

Theorem gA_gzdirect_inst : gzdirect_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzdirectA.gzdirect_okA with (client := gclientA). all: gclose ltac:(idtac; rr_close). all: fail. Qed.

Theorem gA_gzungetc_inst : gzungetc_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzungetcOkA.gzungetc_okA with (client := gclientA). all: gclose ltac:(idtac; rr_close). all: fail. Qed.

Theorem gA_gzgets_inst : gzgets_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzgetsOk2A.gzgets_okA. all: gclose ltac:(idtac; rr_close). all: fail. Qed.

End ApiInstRL.
