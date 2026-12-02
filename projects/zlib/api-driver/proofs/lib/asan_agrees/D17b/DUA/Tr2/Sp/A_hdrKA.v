(* reloc14 675f26f749f4d050d0d04c3433e111a7 *)
(*         (ASan arm 18 [inf_header], r0           ): arm 18's kit over mmap-port's arm 8 allocation phase
   (A8_axA.ax8A): [ax18A_bnd], a dsl_bounded read at the invariant (A8_axA.ax8A_u32's proof with A_u16f.dsl_u16_specA
   and ArmKitM1A.bounded_sim); the model's table steps (ib_put, hd_put, the ihdr store) as implMDA steps; the table
   facts the tail needs (hd_put of the record already filed is the identity; ztinv across ib_put and zt_set_ihdr, U's
   LibRepU.ztinv_ibuf_put / ztinv_set_ihdr over the ASan D-state); the header struct's cells as dsl.c leaves them
   ([h18A_hcells], the ZtRepA.gzh_cellsA view of h18A_gzh). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
(*          (hand re-point,        "UBSan-domain modules ->       's r2 DU twin"): 11-15                      ->                    
   (its zi_ib_update_* lemmas, word for word) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import USpVm U_u8 H_u16 H_bounded.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_hsiteA A_u16f ArmReadA ArmKit25A ArmKitM1A ASpKitTD A_sitesA A_ksiteA ShadowKitA A_csiteA RelroLawsA LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

(* ===================================================================== *)
(** ** The table: hd_put of the filed record, ztinv across ib_put / zt_set_ihdr *)
(* ===================================================================== *)
Lemma hd_update_snoc_sameA : forall (l : list (Z * gz_header)) id g, ~ In id (map fst l) ->
  hd_update (l ++ [(id, g)]) id g = l ++ [(id, g)].
Proof.
  induction l as [|[i x] l IH]; intros id g NI; cbn [app hd_update map fst In] in *.
  - rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; [exfalso; apply NI; left; reflexivity|]. rewrite IH by tauto. reflexivity.
Qed.

Lemma zt_set_heads_idA : forall t, zt_set_heads t (zt_heads t) = t.
Proof. intros []. reflexivity. Qed.

(** a view filed for a known header that no deflate stream names (op_inf_header: a fresh id) keeps ztinv *)
Lemma ztinvA_ibuf_put : forall (d : DS) id b, ZtInvU.ztinv d -> In id (map fst (zt_heads (d_t d))) ->
  (forall e z ds, In e (d_h d) -> h_p e = Some (ZO_def z ds) -> ds_gzhead ds <> id) ->
  ZtInvU.ztinv (sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id b))).
Proof.
  intros d id b (HF & IB & DG & IH & IV & FT & XL & (RD & RI) & IC & WB) Hid ND. LibRepAP.zi_unfoldA.
  cbn [sd_t d_t d_h zt_set_ibufs zt_heads zt_ibufs zt_ihdr zt_next_hid].
  split; [exact HF|]. split.
  - intros k v Hk. destruct (DU.Tr2.LibRepP.zi_ib_update_in _ _ _ _ _ Hk) as [(-> & _)|Hk']; [exact Hid| exact (IB k v Hk')].
  - split; [exact DG|]. split; [exact IH|]. split; [intros Hn; apply DU.Tr2.LibRepP.zi_ib_update_keys_in; exact (IV Hn)|].
    split; [exact FT|]. split; [exact XL|]. split; [split| split; [| exact WB]].
    + intros e z ds Hin Hp C. destruct (DU.Tr2.LibRepP.zi_ib_update_keys_inv _ _ _ _ C) as [E|C'];
        [exact (ND e z ds Hin Hp E)| exact (RD e z ds Hin Hp C')].
    + intros e z st Hin Hp. destruct (RI e z st Hin Hp) as [G0|Gv]; [left; exact G0| right].
      apply DU.Tr2.LibRepP.zi_ib_update_keys_in. exact Gv.
    + exact IC.
Qed.

(** the header ihdr names has a driver view (ib_put came first), so setting ihdr keeps ztinv *)
Lemma ztinvA_set_ihdr : forall (d : DS) id, ZtInvU.ztinv d -> (id <> 0 -> In id (map fst (zt_ibufs (d_t d)))) ->
  ZtInvU.ztinv (sd_t d (zt_set_ihdr (d_t d) id)).
Proof.
  intros d id (HF & IB & DG & IH & IV & FT & XL & RD & RI & WB) HV. LibRepAP.zi_unfoldA.
  cbn [sd_t d_t d_h zt_set_ihdr zt_heads zt_ibufs zt_ihdr zt_next_hid].
  split; [exact HF|]. split; [exact IB|]. split; [exact DG|]. split; [exact IH|]. split; [exact HV|].
  split; [exact FT|]. split; [exact XL|]. split; [exact RD| split; [exact RI| exact WB]].
Qed.

(* ===================================================================== *)
(** ** The model's table steps                                            *)
(* ===================================================================== *)
Section RunT.
  Context {rc : runConstT}.
  Lemma implMDA_ib_putA : forall {B} RNG (id : Z) (b : ibufs) (k : unit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B) (d : DS) s Q ms,
    implMDA RNG (k tt (sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id b)))) s Q ms ->
    implMDA RNG (bindD (ZArmsGen.ib_put id b) k d) s Q ms.
  Proof.
    intros B RNG id b k d s Q ms H.
    apply (A_hsiteA.implMDA_run_bind RNG _ (fun d0 => (tt, sd_t d0 (zt_set_ibufs (d_t d0) (ib_update (zt_ibufs (d_t d0)) id b)))));
      [intros s0; reflexivity| exact H].
  Qed.
  Lemma implMDA_hd_putA : forall {B} RNG (id : Z) (h : gz_header) (k : unit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B) (d : DS) s Q ms,
    implMDA RNG (k tt (sd_t d (zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h)))) s Q ms ->
    implMDA RNG (bindD (ZArmsGen.hd_put id h) k d) s Q ms.
  Proof.
    intros B RNG id h k d s Q ms H.
    apply (A_hsiteA.implMDA_run_bind RNG _ (fun d0 => (tt, sd_t d0 (zt_set_heads (d_t d0) (hd_update (zt_heads (d_t d0)) id h)))));
      [intros s0; reflexivity| exact H].
  Qed.
  Lemma implMDA_set_ihdrA : forall {B} RNG (id : Z) (k : unit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B) (d : DS) s Q ms,
    implMDA RNG (k tt (sd_t d (zt_set_ihdr (d_t d) id))) s Q ms ->
    implMDA RNG (bindD (bindD (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.tget PStateA aptrA zt zobj) (fun t => @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.tput PStateA aptrA zt zobj (zt_set_ihdr t id))) k d) s Q ms.
  Proof.
    intros B RNG id k d s Q ms H.
    apply (A_hsiteA.implMDA_run_bind RNG _ (fun d0 => (tt, sd_t d0 (zt_set_ihdr (d_t d0) id)))); [intros s0; reflexivity| exact H].
  Qed.
  (** a constant bound first *)
  Lemma implMDA_ret_bindA : forall {A B} RNG (a : A) (k : A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B) (d : DS) s Q ms,
    implMDA RNG (k a d) s Q ms -> implMDA RNG (bindD (DslPrimD.ret a) k d) s Q ms.
  Proof.
    intros A B RNG a k d s Q ms H. apply (A_hsiteA.implMDA_run_bind RNG _ (fun d0 => (a, d0))); [intros s0; reflexivity| exact H].
  Qed.
End RunT.

(* ===================================================================== *)
(** ** A zeroed buffer of the arm (A8_axA.obufA at repeatN n 0)            *)
(* ===================================================================== *)
Lemma zlength_repeatN0A : forall n : N, zlength (repeatN n 0) = Z.of_N n.
Proof. intros n. unfold zlength. rewrite repeatN_repeat, repeat_length. lia. Qed.

Section Obuf.
  Context {rc : runConstT}.
  (** a granted buffer, as dsl_zalloc leaves it *)
  Lemma obufA_zeroA : forall (pb : aptrA) (Ab : Z) (n : N) (m : mem),
    rw_cells psegs m (Ab + 16) [CB (Z.to_nat (Z.of_N n)) (repeat (Z_to_bv 8 0) (Z.to_nat (Z.of_N n)))] -> (n <= 256)%N ->
    obufA [(pb, Ab, 16 + Z.of_N n)] (Some (repeatN n 0)) (Ab + 16) m.
  Proof.
    intros pb Ab n m RC NB. exists pb, Ab. rewrite zlength_repeatN0A.
    split; [reflexivity|]. split; [reflexivity|].
    split; [| split; [rewrite repeatN_repeat; apply Forall_forall; intros v Hv; apply repeat_spec in Hv; lia| lia]].
    rewrite repeatN_repeat, repeat_length. unfold to_bytes. rewrite map_repeat.
    replace (Z.to_nat (Z.of_N n)) with (N.to_nat n) in RC by lia. exact RC.
  Qed.

  (** a buffer rides through a step that keeps the arm's new blocks *)
  Lemma obufA_nkeepA : forall pre q o a m m', (forall b, In b q -> In b pre) -> nkeepA pre m m' -> obufA q o a m ->
    obufA q o a m'.
  Proof.
    intros pre q [l|] a m m' SUB K OB; [| exact OB].
    destruct OB as (pb & Ab & -> & -> & RC & BY & LN). exists pb, Ab. split; [reflexivity|]. split; [reflexivity|].
    split; [| split; [exact BY| exact LN]].
    eapply nkeep_rw_cellsA; [exact K| apply SUB; left; reflexivity| unfold ab3_addr; cbn; lia| | exact RC].
    unfold ab3_addr, ab3_size. cbn [fst snd cells_size csize]. unfold zlength. lia.
  Qed.
End Obuf.

(* ===================================================================== *)
(** ** A dsl_bounded read at the allocation phase's invariant              *)
(* ===================================================================== *)
Section H18K.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  (*          (hand, r2): the 11-15 literals of ACI_BUFH / ACI_RSEG by name, as Tr2/Sites/AsanLawsA_r2's aci_bufh_lawA_r2 /
     aci_rseg_lawA_r2 state them (11-15 buf+0x20 = d_stdin__buf + 0x20; the end of the R segment = seg1_lo + 0x1000; the
     relabel had left the first unmapped and mapped the second to an unrelated function's offset, blind spot b) *)
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ addr! (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ addr! (AddrA.seg1_lo + 0x1000) <= snd iv.

  (** a dsl_bounded(cap) at the invariant: the machine's dsl_u16 (its value u in a0, the arm clamps it), the model's
      boundedDA (u mod (cap_clamp cap + 1)) *)
  Lemma ax18A_bnd : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m c pre errv (cap : N)
      {B} (k : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (ra x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ax8A librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv ->
    sp <= ac_sp F - 32 ->   (*        s1-r1             the contract set r4 (ArmStmtA r4: fpA's stack clause reaches
                               ac_sp F - 32 only): the callee's stack below sp; as       's A8_axA r4 (ax8A_mc) *)
    actx_siteA F -> fpA F RNG -> 0 < zlength (d_prog d) -> 0 <= K ->
    ac_lo F + 4096 + 16 <= sp ->
    (forall (m' : mem) (u : Z) (x1' x11' x12' x13' x14' x15' x16' x17' : word),
       ax8A librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps sp frame K (snd (ArmKitM1A.boundedDA cap d)) s m'
         (set_pc c (u16_pc c (to_bytes (d_prog d)))) pre errv ->
       kstepA AI F pre m m' ->
       0 <= u < 65536 -> Z.of_N (fst (ArmKitM1A.boundedDA cap d)) = u mod (cap_clamp (Z.of_N cap) + 1) ->
       implMDA RNG (k (fst (ArmKitM1A.boundedDA cap d)) (snd (ArmKitM1A.boundedDA cap d))) s Q
         (MS (mkR x1' (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz u)
                  x11' x12' x13' x14' x15' x16' x17' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             FR (ret_pc ra) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD (DslPrimD.dsl_bounded DslZlib.Lz cap) k d) s Q
      (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrA.f_dsl_u16) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv cap B k Q FR fc
           ra x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AX SPT AOK FP PLP K0 SPLO KC.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL _].
    assert (MC0 : MemInvAc librep hp AI glob_shzA F RNG d s m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m c)); exists (pre ++ LA2), LBL, errv; exact MO0).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d s m c AOK MC0 PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RV0 & RP0 & VIM0 & PL0).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, IB1, IB3. cbn [fst snd] in BK, BS, BT, IB1, IB3.
    assert (INBL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                     (LBa F (pre ++ LA2) LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
        with (to_ablock (pb, Ab, nb)). apply In_LBa_l. apply in_or_app. left. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.blk_rng_subA AI _ _ _ _ _ pb Ab nb (mv_prog c) (mv_prog_len c) HP INBL)
      as RPG.
    rewrite E1, E2 in RPG. unfold zlength in *.
    (* ==== the model ==== *)
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG (DslPrimD.dsl_bounded DslZlib.Lz cap)
             (ArmKitM1A.boundedDA cap));
      [intros st0; apply ArmKitM1A.dsl_bounded_runA|].
    pose proof (ArmKitM1A.bounded_sim hp (ac_pay F) (ac_cfg F) cap d c REL WF) as (UVAL & REL1 & WF1 & K1).
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    pose proof (ArmKitM1A.boundedD_prstep cap d) as PS1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.prstep_dinv d _ PS1 PCFE DI) as DI1.
    pose proof (mfA_prstep d _ PS1 PCFE) as MF1.
    destruct K1 as (KP & KC' & KF & KH & KT & KA & KB & KS & KN & _).
    pose proof (u16_bounds (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c) ltac:(rewrite E3, E5; lia)) as [UB _].
    fold (u16_val c (to_bytes (d_prog d))) in UB.
    (* ==== the machine: dsl_u16 (A_u16f.dsl_u16_specA) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_u16f.dsl_u16_specA RNG sp (V_A F) c (to_bytes (d_prog d)) (ac_lo F) m FR fc);
        [ exact V | exact PB | exact MI | exact PRE | exact STL | lia | lia
        | right; unfold VSIZE in *; lia | rewrite E1, E2; lia | exact PL0 | exact SHB0 | exact SZV0 | exact SZP0
        | exact RV0 | exact RP0 | exact VIM0
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
        | exact FIMG | exact FV | exact FVS
        | rewrite E1, E2; apply RPG; lia | rewrite E1, E2; apply RPG; lia ]. }
    intros ms' POST.
    destruct POST as (x1' & x11' & x12' & x13' & x14' & x15' & x16' & x17' & m' & -> & MU & WM & MI' & V' & PB' & ST'
                      & SHB' & SZV' & SZP').
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    apply (KC m' (u16_val c (to_bytes (d_prog d)))); [| | exact UB| exact UVAL].
    2: { split.
         - eapply nkeep_rdA; [exact AOK| exact HP| exact MU| exact WM|].
           repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
             first [left; unfold VSIZE, A_V_SIZE in *; lia| right; lia].
         - eapply presF_armA with (S := []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
           apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
           apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
    (* ==== the invariant at the new state ==== *)
    set (c1 := set_pc c (u16_pc c (to_bytes (d_prog d)))) in *.
    set (W0 := [(V_A F + 16, V_A F + 24); (sp - 16, sp)]) in MU.
    assert (WA : warmA F W0 []).
    { subst W0. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
      apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
    assert (SI : scr_ivsA (pre ++ LA2) []) by (intros iv []).
    assert (NI : nb_ivsA pre []) by (intros iv []).
    assert (VBLK : forall b, In b (ac_lb F ++ (pre ++ LA2) ++ LBL) ->
                   ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b).
    { intros b Hb. destruct VFK as (cf & INF & VSZ). destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    assert (FRM' : rw_cells psegs m' sp frame).
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. subst W0. cbn [disjoint_from].
      unfold VSIZE in *. repeat split; lia. }
    assert (STF' : stk psegs m' (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m' (ac_lo F) sp frame ST' FRM' ltac:(lia)) as X. rewrite FSZ in X. exact X. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |];
        subst W0; cbn [disjoint_from]; repeat split; lia. }
    assert (SZS' : stk_shz0 psegs m' (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
      rewrite nshz_val by lia. rewrite shadow_of_div. subst W0. cbn [disjoint_from].
      unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in *. clear - RV0 ALO ALS AL AH AB47 AAB SPLO. Z.div_mod_to_equations.
      repeat split; lia. }
    assert (SCR' : scratch_okA m' (snd (ArmKitM1A.boundedDA cap d)) (pre ++ LA2)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
        [exact SCR| exact KT| exact MU| exact WM| | | | |]; try (subst W0; cbn [disjoint_from]; repeat split; lia).
      intros b Hb. assert (Hb' : In b (ac_lb F ++ (pre ++ LA2) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (VBLK b Hb') as VB. pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m b HP Hb') as (R1 & R2 & R3).
      subst W0. cbn [disjoint_from]. unfold A_V_SIZE in *. repeat split; lia. }
    assert (MO' : MemInvAo librep hp AI glob_shzA F RNG (snd (ArmKitM1A.boundedDA cap d)) s m' c1 (pre ++ LA2) LBL errv).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_csiteA.minvo_close_csA
        with (d := d) (m := m) (W := W0) (S := []) (c := c);
        try eassumption; try reflexivity. }
    split; [exact MO'|]. split; [exact FRM'|]. split; [exact FSZ|]. split; [exact SPL4|].
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0|].
             eapply presF_armA; eassumption. }
    split; [rewrite KH; exact EH|]. split; [rewrite KT; exact ET|]. split; [rewrite KB; exact EB|].
    split; [rewrite KA; exact EA|].
    split; [replace K with (K + 0) by lia; eapply mfA_trans; [exact MF| exact MF1| lia| lia]|].
    split; [exact DI1|]. split; [exact PWS|].
    split.
    { eapply librep_frameN with (W := W0) (S := []) (pre := pre); try eassumption. }
    exact ABO2.
  Qed.
End H18K.
