(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET +      (         ,                              helper, item ICOPY;            row 29;           ):
                     (                  ): port_r4 +            , then retarget_r5 +            , one file per call:
   NO image literal (every address goes through AddrA names, which the port maps to AddrAU); no 6-8 digit decimal
   that is an image value (only 2^23 and listing line numbers in comments);                                       
   inflateCopy api-driver.asan-ubsan vs                EQUAL (338/338), so the 17b Both code offsets hold on AU.
   The data the walks read (the .got shadow-base cell, image bytes) come from the placed AU image facts (DAUImg,
   RtCellsA), so the AU build checks them; no image-data literal stands in the text.
   NO STATEMENT CHANGED. No      edit (every sentence under 0.5 s u). *)
(* DRAFT (              , by its copy of       's                    ): G3 of        gifts (                                      ), taker               
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* pc-inflate (ASan inflate API ring:        's ICOPY): inflateCopy's tail on the set-16 dsl ASan image, from
   memcpy(dest, source, 112)'s entry to the return with Z_OK, as ONE machine piece over the walks of A_icF / A_icF2 and
   mmap-port's __asan_memcpy (D6A/AsanCalleeF6a.asan_memcpy_run6aF_ok, three calls):
   - [mcpyA]: one __asan_memcpy call in the footprint form, the contract and its post at the caller's registers;
   - [aicA_tail]: dest := the source z_stream with state := C; the copy C := the source state with strm := pd,
     window := W', lencode / distcode / next rebased; W' := the source window's bytes when there is one.
   Addresses through AddrA only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require CatExec SeqExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require PropExec Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_keepWA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_icStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_icF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_icF2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_icwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation rdnL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.rdn.

(** n bytes read back (A_stgCA's bytes_at_of_rdnS) *)
Lemma bytes_at_of_rdnI : forall (M : mem) n a bs,
  rdnL OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) n = Some bs -> 0 <= a -> a + Z.of_nat n <= 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M a bs.
Proof.
  intros M n. induction n as [|n IH]; intros a bs H Ha Hn.
  - cbn in H. injection H as <-. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - rewrite Mem.rdn_unfold in H.
    destruct (Mem.mrd psegs M (Mem.wa a)) as [b|] eqn:E; [|discriminate].
    rewrite Mem.wa_succ in H.
    destruct (rdnL psegs M (Mem.wa (a + 1)) n) as [r|] eqn:E2; [|discriminate]. injection H as <-.
    pose proof (IH (a + 1) r E2 ltac:(lia) ltac:(lia)) as (_ & L & B).
    split; [lia|]. split; [cbn [length]; lia|].
    intros [|i] Hi; [rewrite Z.add_0_r; exact E|].
    cbn [nth_error]. rewrite <- (B i ltac:(cbn [length] in Hi; lia)). f_equal. f_equal. lia.
Qed.

(** the bytes of cells, read back *)
Lemma rdn_of_cellsI : forall (m : mem) A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs ->
  rdnL OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa A) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes cs).
Proof.
  intros m A cs [[WF B] _]. pose proof (cells_bytes_length cs WF) as CL.
  pose proof (Mem.bytes_at_rdn psegs m A (cells_bytes cs) 0 (cells_size cs) B ltac:(lia)) as R.
  rewrite Z.add_0_r in R. rewrite R. f_equal. rewrite skipn_O, firstn_all2 by lia. reflexivity.
Qed.

(** the copied cells at the destination: memcpy wrote their bytes there *)
Lemma cells_of_wbytesI : forall F (m m' : mem) D cs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_wf cs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m D (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs)) -> D + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) < 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS.CatExec.wbytes m (wz D) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes cs)) m' ->
  (forall i, (i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs)%nat -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F (D + Z.of_nat i)) ->
  (forall x, m x <> None -> m' x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' D cs.
Proof.
  intros F m m' D cs WF WR DL AO OUT GR. pose proof (cells_bytes_length cs WF) as CL.
  destruct WR as (W0 & W1 & WW).
  assert (BW : bytes_at psegs (CatExec.wbytes m (wz D) (cells_bytes cs)) D (cells_bytes cs)).
  { apply (bytes_at_of_rdnI _ (length (cells_bytes cs))); [| lia| lia].
    apply SeqExec.rdn_wbytes_hit. change (wz D) with (Mem.wa D). rewrite Mem.wa_unsigned by lia. lia. }
  split; [split; [exact WF|]|].
  - eapply ShadowKitA.bytes_at_agree; [exact BW| exact AO|]. intros i Hi. apply OUT. lia.
  - split; [exact W0|]. split; [exact W1|]. intros i Hi.
    apply (ShadowKitA.wmono_grow psegs m m' GR). apply WW. exact Hi.
Qed.

Section Tail.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(** one __asan_memcpy(D, Sx, n) call at the caller's sp, n > 0: the contract, its post at the caller's registers *)
Lemma mcpyA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo D Sx : Z) (n : nat) (bs : list byte)
    (Q : machine_state -> Prop) (m : mem)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  rdnL OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (wz Sx) n = Some bs ->
  0 <= D -> D + Z.of_nat n < 2 ^ 64 -> 0 <= Sx -> Sx + Z.of_nat n < 2 ^ 64 ->
  (D + Z.of_nat n <= Sx \/ Sx + Z.of_nat n <= D) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m D (Z.of_nat n) -> (0 < n)%nat ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m Sx (Z.of_nat n) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m D (Z.of_nat n) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m Sx (Z.of_nat n) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m D (Z.of_nat n) ->
  rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo -> lo <= sp - AM_STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - AM_STK -> sp <= 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m sp AM_STK ->
  (D + Z.of_nat n <= sp - AM_STK \/ sp <= D) -> (Sx + Z.of_nat n <= sp - AM_STK \/ sp <= Sx) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - AM_STK) AM_STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG Sx (Z.of_nat n) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG D (Z.of_nat n) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG Sx (Z.of_nat n) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG D (Z.of_nat n) ->
  (forall (m' : mem) (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out sp AM_STK) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS.CatExec.wbytes m (wz D) bs) m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' sp AM_STK -> (forall x, m x <> None -> m' x <> None) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (wz sp) gp tp t0' t1' t2' s0 s1 (wz D) a1 a2 a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz D) (wz Sx) (wz (Z.of_nat n)) a3 a4 a5 a6 a7
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.A_MEMCPY) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc sp lo D Sx n bs Q m ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    RD D0 DN S0 SN DSJ MAPD NP SHS SHD AWS AWD RT MI ST LI LS HL SPH SZ0 DSK SSK RIMG RSTK RS RD' WS WD K.
  assert (MAPS : MemRel.mapped m (sp - AM_STK) AM_STK).
  { destruct (stk_split _ _ _ (sp - AM_STK) _ ST ltac:(unfold AM_STK in *; lia)) as [_ ST2].
    pose proof (A_keepWA.stk_mappedK m _ _ ST2 ltac:(unfold AM_STK in *; lia)) as MP.
    replace (sp - (sp - AM_STK)) with AM_STK in MP by lia. exact MP. }
  assert (SPU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; unfold HIGHMEM_LO, AM_STK in *; lia).
  eapply evtF_cut.
  { eapply (AsanCalleeF6a.asan_memcpy_run6aF_ok RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m
              D Sx n bs); rewrite ?SPU;
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
    all: first [ assumption | reflexivity | lia | exact RIMG
               | (intros _; exact (conj SHS (conj SHD (conj AWS AWD)))) | (intros _; exact (conj WS WD)) ]. }
  intros ms' POST.
  destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS3 & AO3 & SZ3 & GR3 & MI3).
  subst ms'.
  change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in MI3, SZ3.
  rewrite SPU in AO3, SZ3.
  apply K; [exact AO3| exact SZ3| exact GR3| exact MI3| exact (A_keepWA.stk_growK m m3 _ _ ST GR3)].
Qed.

(** ZLIB 1.4 (            ,           ): the same call for ANY n, zero included (the 1.4 window copy is
    memcpy(window', window, whave) and whave may be 0): the shadow and window premises are asked only for n > 0, as
    the callee's own contract asks them *)
Lemma mcpyA0 : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo D Sx : Z) (n : nat) (bs : list byte)
    (Q : machine_state -> Prop) (m : mem)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  rdnL OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (wz Sx) n = Some bs ->
  0 <= D -> D + Z.of_nat n < 2 ^ 64 -> 0 <= Sx -> Sx + Z.of_nat n < 2 ^ 64 ->
  (D + Z.of_nat n <= Sx \/ Sx + Z.of_nat n <= D) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m D (Z.of_nat n) ->
  (0 < Z.of_nat n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m Sx (Z.of_nat n) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m D (Z.of_nat n)
                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m Sx (Z.of_nat n) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m D (Z.of_nat n)) ->
  rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo -> lo <= sp - AM_STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - AM_STK -> sp <= 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m sp AM_STK ->
  (D + Z.of_nat n <= sp - AM_STK \/ sp <= D) -> (Sx + Z.of_nat n <= sp - AM_STK \/ sp <= Sx) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - AM_STK) AM_STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG Sx (Z.of_nat n) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG D (Z.of_nat n) ->
  (0 < Z.of_nat n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG Sx (Z.of_nat n) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG D (Z.of_nat n)) ->
  (forall (m' : mem) (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out sp AM_STK) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS.CatExec.wbytes m (wz D) bs) m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' sp AM_STK -> (forall x, m x <> None -> m' x <> None) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (wz sp) gp tp t0' t1' t2' s0 s1 (wz D) a1 a2 a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz D) (wz Sx) (wz (Z.of_nat n)) a3 a4 a5 a6 a7
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.A_MEMCPY) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc sp lo D Sx n bs Q m ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    RD D0 DN S0 SN DSJ MAPD SHA RT MI ST LI LS HL SPH SZ0 DSK SSK RIMG RSTK RS RD' WSA K.
  assert (MAPS : MemRel.mapped m (sp - AM_STK) AM_STK).
  { destruct (stk_split _ _ _ (sp - AM_STK) _ ST ltac:(unfold AM_STK in *; lia)) as [_ ST2].
    pose proof (A_keepWA.stk_mappedK m _ _ ST2 ltac:(unfold AM_STK in *; lia)) as MP.
    replace (sp - (sp - AM_STK)) with AM_STK in MP by lia. exact MP. }
  assert (SPU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; unfold HIGHMEM_LO, AM_STK in *; lia).
  eapply evtF_cut.
  { eapply (AsanCalleeF6a.asan_memcpy_run6aF_ok RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m
              D Sx n bs); rewrite ?SPU;
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
    all: first [ assumption | reflexivity | lia | exact RIMG ]. }
  intros ms' POST.
  destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS3 & AO3 & SZ3 & GR3 & MI3).
  subst ms'.
  change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in MI3, SZ3.
  rewrite SPU in AO3, SZ3.
  apply K; [exact AO3| exact SZ3| exact GR3| exact MI3| exact (A_keepWA.stk_growK m m3 _ _ ST GR3)].
Qed.

End Tail.

(** a zero shadow survives a store that misses it *)
Lemma shz0_munchI : forall W (m m' : mem) P len, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' ->
  0 <= P -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from W (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P) (len / 8) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P len.
Proof.
  intros W m m' P len SZ MU P0 P8 L8 L0 DJ. unfold shz0, u8ro in *.
  rewrite (A_dkitF.nshz_al P len) in * by assumption.
  eapply bytes_at_transport; [exact SZ| exact MU|]. rewrite repeat_length, Z2Nat.id by (Z.div_mod_to_equations; lia).
  exact DJ.
Qed.

(** memcpy's write as a store over its intervals *)
Lemma mcpy_munchI : forall (m m' : mem) sp D bs, 0 <= D -> D + Z.of_nat (length bs) <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out sp AM_STK) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS.CatExec.wbytes m (wz D) bs) m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch ((D, D + Z.of_nat (length bs)) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.fr_ivs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out sp AM_STK)) m m'.
Proof.
  intros m m' sp D bs D0 DL AO x Hx. cbn [outside] in Hx. destruct Hx as [H1 H2].
  pose proof (A_zallocA.agree_out_munch _ _ _ AO x H2) as E. rewrite E.
  apply MemRel.wbytes_inside; [exact D0| exact DL| exact H1].
Qed.

(** the source z_stream's cells, split where inflateCopy reads and writes them *)
Lemma zs_cellsA_split : forall (m : mem) X z0 st za zf opq z1,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.zs_cellsA z0 st za zf opq z1) <->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m X [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 56 z0] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (X + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz st)]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (X + 64) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz za); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz zf); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz opq); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 z1].
Proof.
  intros m X z0 st za zf opq z1. unfold zs_cellsA.
  change [CB 56 z0; C8 (wz st); C8 (wz za); C8 (wz zf); C8 (wz opq); CB 24 z1]
    with ([CB 56 z0] ++ [C8 (wz st)] ++ [C8 (wz za); C8 (wz zf); C8 (wz opq); CB 24 z1]).
  rewrite !Startup_kit.rw_cells_app. cbn [cells_size csize Nat.add].
  replace (X + Z.of_nat 56 + Z.of_nat 8) with (X + 64) by lia. replace (X + Z.of_nat 56) with (X + 56) by lia.
  tauto.
Qed.

(** the state's cells, split where inflateCopy reads and writes them *)
(* ZLIB 1.4 (            ,           ): A_icwStmt's 1.4 cells (wbits 68, whave 76, window 88, lencode / distcode
   120 / 128, next 160) *)
Lemma is_cellsA_split : forall (m : mem) X strm mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.is_cellsA strm mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5) <->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m X [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz strm)]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (X + 8) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz mode); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 56 b1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz wbits); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 4 b2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz whave); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 b2']
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (X + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz win)] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (X + 96) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 b3]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (X + 120) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz lc); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz dc)] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (X + 136) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 b4]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (X + 160) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz nx)] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (X + 168) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 7008 b5].
Proof.
  intros. unfold is_cellsA.
  change [C8 (wz strm); C4 (wz mode); CB 56 b1; C4 (wz wbits); CB 4 b2; C4 (wz whave); CB 8 b2'; C8 (wz win); CB 24 b3;
          C8 (wz lc); C8 (wz dc); CB 24 b4; C8 (wz nx); CB 7008 b5]
    with ([C8 (wz strm)] ++ [C4 (wz mode); CB 56 b1; C4 (wz wbits); CB 4 b2; C4 (wz whave); CB 8 b2'] ++ [C8 (wz win)]
          ++ [CB 24 b3] ++ [C8 (wz lc); C8 (wz dc)] ++ [CB 24 b4] ++ [C8 (wz nx)] ++ [CB 7008 b5]).
  rewrite !Startup_kit.rw_cells_app. cbn [cells_size csize Nat.add].
  replace (X + Z.of_nat 8 + Z.of_nat 80 + Z.of_nat 8 + Z.of_nat 24 + Z.of_nat 16 + Z.of_nat 24 + Z.of_nat 8)
    with (X + 168) by lia.
  replace (X + Z.of_nat 8 + Z.of_nat 80 + Z.of_nat 8 + Z.of_nat 24 + Z.of_nat 16 + Z.of_nat 24) with (X + 160) by lia.
  replace (X + Z.of_nat 8 + Z.of_nat 80 + Z.of_nat 8 + Z.of_nat 24 + Z.of_nat 16) with (X + 136) by lia.
  replace (X + Z.of_nat 8 + Z.of_nat 80 + Z.of_nat 8 + Z.of_nat 24) with (X + 120) by lia.
  replace (X + Z.of_nat 8 + Z.of_nat 80 + Z.of_nat 8) with (X + 96) by lia.
  replace (X + Z.of_nat 8 + Z.of_nat 80) with (X + 88) by lia. replace (X + Z.of_nat 8) with (X + 8) by lia.
  tauto.
Qed.

(** an 8-byte cell as 8 bytes, whatever it holds *)
Lemma c8_cbI : forall (m : mem) A v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v] -> exists j, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j].
Proof. intros m A v H. exact (rw_cells_forget psegs m A [C8 v] H). Qed.
