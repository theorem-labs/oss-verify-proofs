(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep RT_artfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require D_defs D_libiface L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iclifts RT_stackmalloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzLibContractsB GzReadContractsB RtCalleesB
  GzReadCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require ArtIsn IcptSnB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require PGzeofB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require PGztellB PGzbufferB PGzerrorB PGzoffsetB PGzclearerrB PGzrewindB
  PGzseekB PGz_errorB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB GzZrdB GzZriB GzFkA GzStackB GzCalleesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require GzLseekA GzCCalleesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzErrno14B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require HandoffImage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require RT_state RT_malcore_stmt RT_refillstmt RT_sys_stmt RT_sys_fixed
  RT_sys_grant RT_sys_madvise RT_sys_munmap RT_refill RT_contracts RT_malsec RT_freestmt RT_drain_ldefs RT_drain_istmt
  RT_drain_fin RT_freeFin RT_dsec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** errno's cell (4 bytes at TP_A - 164 = 0x604cec) is a client static: B's fourth CLIENT_STATIC range
    (0x604410, 0x6066b8) holds it, clear of RT_STATIC and of the lib's cells (GzBT/GzApiInstW's [gA_cl_errnoW]). *)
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
        | st_range ltac:(do 2 right; left; reflexivity) | st_range ltac:(do 3 right; left; reflexivity) ].
Qed.

(** GzB/GzErrno14B's two laws at the instance (the A text's proofs at B's image): errno's cell lies in the image's
    writable static TLS block ([HandoffImage.seg_rw_errno] at B's ERRNO_A), so it is a 4-byte cell in every memory;
    at [tp = TP_A] it lies below [lo] and apart from every owned block; a write to it and to the free stack and the
    owned blocks keeps [genvA] and frames the caller with errno's cell alone. *)
Lemma gA_errno_cellA_any : forall m : word -> option byte, errno_cellA m.
Proof.
  intros m. destruct (HandoffImage.seg_rw_ok_sound bsegs D_defs.ERRNO_A 4 HandoffImage.seg_rw_errno m) as [Wr St].
  destruct (HandoffImage.stk_bytes bsegs m D_defs.ERRNO_A 4 St) as (bs & Hl & Hb).
  destruct (HandoffImage.cells_c4_of bsegs m D_defs.ERRNO_A bs Hl Hb) as (v & Hc).
  exists v. assert (E : TP_A - 164 = D_defs.ERRNO_A) by reflexivity. rewrite E. split; [exact Hc| exact Wr].
Qed.

(* r3 (f6w): both laws proved here again at errno form (GzB/GzErrno14B, both laws at
   tp = Z_to_bv 64 TP_A); the proofs are f6k's. *)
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
  - destruct (stk_split bsegs m lo (bv_unsigned sp') (bv_unsigned sp) ST ltac:(lia)) as [ST1 _].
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

(** The runtime contracts at B's RTA, closed: the A text's term at B's runtime tier. *)
Module RcaR.
Import RT_state RT_malcore_stmt RT_refillstmt RT_sys_stmt RT_sys_fixed RT_sys_grant RT_sys_madvise RT_sys_munmap
  RT_refill RT_contracts RT_malsec RT_freestmt RT_drain_ldefs RT_drain_istmt RT_drain_fin RT_freeFin RT_dsec.
Definition RCA : rt_contracts RTA :=
  rta_contracts (refill_ok fixed_commit_ok) (mal_core_sec grant_node_ok fixed_commit_pab_ok)
    (rta_free (drain_ok fixed_commit_ok ((fun MN AN p HOK => item_sec_ok p MN AN HOK) munmap_ok madvise_ok))
       fixed_commit_ok).
End RcaR.

Section ApiInstR1.
Context {DS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Ceiling -> Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : Ceiling -> DS -> M GSt Z.
Variable i_init2 : Ceiling -> M GSt ((IRealS.istate gptr) + Z).
Variable i_inflate : (IRealS.istate gptr) -> list Z -> Z -> M GSt ((IRealS.istate gptr) * Z * list Z * Z * option (list Z)).
Variable i_reset : (IRealS.istate gptr) -> (IRealS.istate gptr).
Variable i_end : Ceiling -> (IRealS.istate gptr) -> M GSt Z.
Variable gfuel : nat.
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variable dinv : deflate_state -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : (IRealS.istate gptr) -> Z).
Variable cstack_of : gz_callee -> Z.
Variable xs : gz_xcA -> Z.
Variables (crC crK : Z) (crphi : DS -> Z).
Variable CE : Ceiling.

Local Notation GOPSC := (@gzops CE DS (IRealS.istate gptr) strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
                           (i_init2 CE) i_inflate i_reset (i_end CE)).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstack_of xs).

(** The credit terms' signs (S2's refund form; gzseek's charge). *)
Hypothesis HC : 0 <= crC.
Hypothesis HKC : 0 <= crK.
(* r3: errno's two laws are the lemmas above (no section hypothesis). *)

(** lseek and free at the instance. *)
Lemma gA_lseek_instR : lseek_cspecA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof. eapply GzLseekA.gA_lseek_cspecA; first [ exact rta_art_facts | (intros; reflexivity) | reflexivity ]. Qed.

Lemma gA_free_instR : free_specA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof.
  eapply gA_free_specA;
    first [ exact rta_art_facts | exact (rc_free _ RcaR.RCA) | (intros; reflexivity) | reflexivity ].
Qed.

(** A stack fact: the caller's budget unfolded one level (GzStackB's frA over leafA and its callees' budgets). *)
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

Local Ltac ri_arith :=
  lazymatch goal with
  | |- _ /\ _ => split; ri_arith
  | |- _ = _ => reflexivity
  | |- (_ <= _)%nat => first [ (cbn; lia) | (apply Nat.leb_le; vm_compute; reflexivity) ]
  | |- _ <= _ => first [ stk | (cbn; lia) | (apply Z.leb_le; vm_compute; reflexivity) ]
  end.

Local Ltac errno_close :=
  lazymatch goal with
  | |- errno_cell_lawA _ _ => exact gA_errno_cell_lawA
  | |- errno_write_lawA _ _ _ => exact gA_errno_write_lawA
  end.

Local Ltac ri_close :=
  first [ exact gA_lseek_instR | exact gA_free_instR | exact gA_env_laws | exact gA_client_laws
        | exact (gA_zrd_keep gaddr dx ds dw dp dh db dinv) | exact gA_zri_keep
        | exact (gA_zrd_framed gaddr dx ds dw dp dh db dinv) | exact gA_zri_framed
        | exact rta_art_facts | exact gA_nstep_obs | exact gA_owned_align | exact gA_owned_align8
        | exact gA_rd_frame | exact gA_client_keep
        | exact gA_cl_errnoR | errno_close | exact HC | exact HKC
        | apply gA_law_A_client | apply gA_law_A_keep
        | ri_arith | (intros; reflexivity) | lia ].

(** ** The leaves *)
Theorem gA_gztell_inst : gztell_stmtA GOPSC gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGztellB.gztell_okA with (client := gclientA); ri_close. Qed.

Theorem gA_gzeof_inst : gzeof_stmtA GOPSC gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzeofB.gzeof_okA with (client := gclientA); ri_close. Qed.

Theorem gA_gzbuffer_inst : gzbuffer_stmtA GOPSC gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzbufferB.gzbuffer_okA with (client := gclientA); ri_close. Qed.

Theorem gA_gzerror_inst : gzerror_stmtA GOPSC gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA gclientA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzerrorB.gzerror_okA; ri_close. Qed.

(** ** lseek and free *)
Theorem gA_gzoffset_inst : gzoffset_stmtA GOPSC gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzoffsetB.gzoffset_okA with (client := gclientA) (cpc_of := cpcA) (cstack_of := cstack_of); ri_close. Qed.

Theorem gA_gzclearerr_inst : gzclearerr_stmtA GOPSC gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  eapply PGzclearerrB.gzclearerr_okA with (client := gclientA) (cpc_of := cpcA) (cstack_of := cstack_of); ri_close.
Qed.

Theorem gA_gzrewind_x_inst : gzrewind_x_stmtA GOPSC gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  eapply PGzrewindB.gzrewind_x_okA with (client := gclientA) (cpc_of := cpcA) (cstack_of := cstack_of); ri_close.
Qed.

Theorem gA_gzrewind_inst : gzrewind_stmtA GOPSC gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  eapply PGzrewindB.gzrewind_okA with (client := gclientA) (cpc_of := cpcA) (cstack_of := cstack_of); ri_close.
Qed.

Theorem gA_gzseek_inst : gzseek_stmtA GOPSC gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi.
Proof. eapply PGzseekB.gzseek_okA with (client := gclientA); first [ exact gA_gzrewind_x_inst | ri_close ]. Qed.

(** ** malloc, strlen and gz_error *)
Lemma gA_malloc_instR : malloc_specA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof.
  eapply gA_malloc_specA;
    first [ exact rta_art_facts | exact (rc_malloc _ RcaR.RCA) | exact ArtIsn.rta_live_shadow
          | (intros; reflexivity) | reflexivity ].
Qed.

(** gz_error's credit row (the new message's malloc) and the leaf budgets its proof reads. *)
Hypothesis CR_ERR : mcost 1 <= cr_pcr FGz_error.
Hypothesis CSTK0 : forall cf, 0 <= cstack_of cf.
(** A hypothesis here: snprintf (3 arguments) at the B instance.  A proves it from GzC3A/ISnBr. *)
Hypothesis SNP3 : IcptSnB.snprintf3_cspecA gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.

Lemma gA_strlen_instR : strlen_cspecA gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof. eapply GzCCalleesB.gA_strlen_cspecA; first [ exact rta_art_facts | exact rta_strlen | reflexivity ]. Qed.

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
  eapply PGz_errorB.gz_error_okA with (client := gclientA) (cpc_of := cpcA) (cstack_of := cstack_of);
    first [ exact CR_ERR | exact CSTK0 | exact gA_strlen_instR | exact SNP3 | exact gA_malloc_instR | (split; lit1)
          | ri_close ].
Qed.

End ApiInstR1.
