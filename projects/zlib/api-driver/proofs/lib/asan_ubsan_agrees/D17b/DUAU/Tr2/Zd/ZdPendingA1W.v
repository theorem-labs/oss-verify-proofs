(*                                (                        ;                    assignment,        /        routes; AU r2 = the
   ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/Zd/ZdPendingA1W.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/DUA/Zd/ZdPendingA1W.v md5                                  (five-pattern guard OK):                          
              +                , then                +                 (                  ). Dis compare (                 ):
   deflatePending is EQUAL up to addresses on the AU r2 pin and the 11-15 Both 17b asan-ubsan build (580 bytes, 145
   instructions each; the 2 differing instructions are auipc + ld low halves: the .got slot of
   __asan_shadow_memory_dynamic_address, the same symbol on both, and an 8-byte .rodata constant whose value is EQUAL); the
   ASan r2 deflatePending is 528 bytes, so the ASan r2 walk is not relabelled. port_r4: no WARN / NAME / GONE line;
   retarget_r5: no image literal (output = input). The WALK half of the 11-15 Both split (the placed AU                is the
   non-walk half and is Required here): ZdPendingA1W.apd_walkA, used by the AU Zd/ZdPendingA2 (proof of
   ZdStmt2A.deflatePending_stmtA). Hand edits after the port: none. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                                 (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zd/ZdPendingA1W.v (b5 (                ), seat of             ,           ), handed in in
                        NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5 (                ), seat of             ,           ): the WALK part of the both twin of
   DUA/Zd/ZdPendingA1.v under the split by name, NOT built, NOT a delivery. RE-WALKED on the both listing of
   deflatePending (B l.98655-     , read whole; rules                         ): the statement [apd_walkA] is the
   template's, word for word. The both code against the ASan code:
   - eight trap checks (its one `unimp` at + 0x1d0): the stream pointer 8-aligned; the state not NULL (twice) and
     8-aligned (three times); the two u32 targets 4-aligned: all hold by [apdA_geo];
   - the registers: the stream pointer waits in a4 (ASan: a7), the shadow base in a6 (ASan: a5), the shadow address
     of pv + 56 in a7 (ASan: a6); the status test and the slow path of the *bits check write a5 (ASan: a7);
   - the three cut points: + 0xe4, + 0x138, + 0x188 (ASan: + 0xd4, + 0x114, + 0x150).
   The comments below are the ASan template's and describe the ASan image, except the lines marked BOTH. *)
(* reloc14 2beb30e84090b58df901d9e6fd2c9cce *)
(*              (ASan deflate, deflatePending's whole call, part 1): the walk of deflatePending on the set-16 dsl ASan
   image (       , partd/dis/a_deflatePending.s) in the footprint form, on a legal stream with both out-pointers not
   NULL (ZdSetHeaderA1's recipe): the 16-byte frame, deflateStateCheck inline, *pending := state->pending (the low 32
   bits) and *bits := state->bi_valid, each store after ASan's 4-byte check of its target (the shadow byte r of the
   target's granule: r = 0, or the slow path's (p & 7) + 3 < r), then Z_OK. U: ZdRawU.deflatePending_raw. *)
(* zlib 1.4 (                 ): the state is 5968 bytes; *bits is stored before *pending; *pending is stored
   through a 32-bit fit test, so the walk takes `0 <= pend < 2 ^ 32` (s2's ZdRawU.deflatePending_raw). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_flag.   (* rt_cellsA_munch, sxb_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
(* b5: the split by name (            's        of       ): the non-walk part of this text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdPendingA1.

(* b5: the template's four proof tactics (Local in the non-walk part, so they do not come through its Require) *)
Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dkitF.shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

(** BOTH image: the trap check of a u32 pointer's alignment (`and a4,p,3 ; bnez a4 -> unimp`) *)
Lemma land3A : forall x, 0 <= x -> x mod 4 = 0 -> Z.land x 3 = 0.
Proof. intros x H Hm. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. change (2 ^ 2) with 4. exact Hm. Qed.


Section Walk.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

Lemma apd_walkA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S pc bc : Z)
    (Q : machine_state -> Prop) (m : mem) (za zf st pend bv : Z) (jp jb : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdPendingA1.apdA_geo sp lo pv S pc bc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdPendingA1.apdA_fp RNG sp pv S pc bc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> rt_cellsA m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 S); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 za); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 zf)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 st)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 40) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pend)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 5940) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 bv)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pc [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 jp] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m bc [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 jb] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pc 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m bc 4 ->
  0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_drkStmt.drk_status_ok st -> -2 ^ 31 <= bv < 2 ^ 31 -> 0 <= pend < 2 ^ 32 ->
  (forall (m' : mem) (y5 y11 y12 y13 y14 y15 y16 y17 : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 16, sp); (pc, pc + 4); (bc, bc + 4)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> rt_cellsA m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' pc [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 pend)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' bc [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 bv)] ->
     Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 y5 x6 x7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 pc) (Z_to_bv 64 bc) x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdPendingA1.A_DPD) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc sp lo pv S pc bc Q m za zf st pend bv jp jb x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21
    x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 GEO FP ST MI RT ZS SC C40 C5940 CPC CBC SZP SZS ZPC ZBC ZA ZF SOK BVR PND K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI
                   & PCI & PC4 & PCM & PCK & PCV & PCS & BCI & BC4 & BCM & BCK & BCV & BCS & PCB).
  (* every disjunction hidden from lia (brF_* and the store tactic call lia on the whole context, which case-splits each
     visible disjunction); unhidden only around the stores that need them *)
  hide PVA. hide SA. hide PS. hide PCK. hide PCV. hide PCS. hide BCK. hide BCV. hide BCS. hide PCB.
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS & RPC & RPCS & RBC & RBCS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_DPD in *.
  destruct (shz4_byteA m pc PC4 ltac:(clear - PCI; lia) ZPC) as (r1 & R1 & UPC). hide R1.
  destruct (shz4_byteA m bc BC4 ltac:(clear - BCI; lia) ZBC) as (r2 & R2 & UBC). hide R2.
  clear ZPC ZBC.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, PCM, BCM.
  hide PVM. hide SM. hide PCM. hide BCM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, UPC, UBC, RPCS, RBCS. unfold SHB in SZP, SZS, RPVS, RSS, SHV, UPC, UBC, RPCS, RBCS.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (unhide PVM; clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (unhide SM; clear - S0 SM; lia).
  assert (PCR : 0 < pc /\ pc + 4 <= 2 ^ 47) by (unhide PCM; clear - PCI PCM; lia).
  assert (BCR : 0 < bc /\ bc + 4 <= 2 ^ 47) by (unhide BCM; clear - BCI BCM; lia).
  assert (SPS : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17592186044416 + 2147450880)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17592186044416 + 2147450880)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SCS : 2147450880 <= Z.shiftr pc 3 + 2147450880 /\ Z.shiftr pc 3 + 2147450880 + 1 <= 17592186044416 + 2147450880)
    by (clear - PCR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SBS : 2147450880 <= Z.shiftr bc 3 + 2147450880 /\ Z.shiftr bc 3 + 2147450880 + 1 <= 17592186044416 + 2147450880)
    by (clear - BCR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  set (SVC := Z.shiftr pc 3 + 2147450880) in *.
  assert (ESVC : id (SVC = Z.shiftr pc 3 + 2147450880)) by reflexivity. clearbody SVC.
  set (SVB := Z.shiftr bc 3 + 2147450880) in *.
  assert (ESVB : id (SVB = Z.shiftr bc 3 + 2147450880)) by reflexivity. clearbody SVB.
  assert (STR : -2 ^ 31 <= st < 2 ^ 31) by (unfold drk_status_ok in SOK; cbn [In] in SOK; clear - SOK; lia).
  (* the targets apart from every shadow window (shadow band vs application memory) *)
  assert (DJ1 : pc + 4 <= SVP \/ SVP + 14 <= pc) by (unhide PCM; clear - PCM SPS; lia).
  assert (DJ2 : pc + 4 <= SVS \/ SVS + 746 <= pc) by (unhide PCM; clear - PCM SSS; lia).
  assert (DJ3 : pc + 4 <= SVB \/ SVB + 1 <= pc) by (unhide PCM; clear - PCM SBS; lia).
  assert (DJ4 : pc + 4 <= SVC \/ SVC + 1 <= pc) by (unhide PCM; clear - PCM SCS; lia).
  hide DJ1. hide DJ2. hide DJ3. hide DJ4.
  (* zlib 1.4: *bits is stored first, so ITS target must be apart from every window read after it *)
  assert (DJB1 : bc + 4 <= SVP \/ SVP + 14 <= bc) by (unhide BCM; clear - BCM SPS; lia).
  assert (DJB2 : bc + 4 <= SVS \/ SVS + 746 <= bc) by (unhide BCM; clear - BCM SSS; lia).
  assert (DJB3 : bc + 4 <= SVC \/ SVC + 1 <= bc) by (unhide BCM; clear - BCM SCS; lia).
  assert (DJB4 : bc + 4 <= SVB \/ SVB + 1 <= bc) by (unhide BCM; clear - BCM SBS; lia).
  hide DJB1. hide DJB2. hide DJB3. hide DJB4.
  assert (LPC : Z.land pc 7 = pc mod 8) by (apply land7A; clear - PCR; lia).
  assert (LBC : Z.land bc 7 = bc mod 8) by (apply land7A; clear - BCR; lia).
  pose proof (munch_refl [(sp - 16, sp); (pc, pc + 4); (bc, bc + 4)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* zlib 1.4 (                 ; ASan image, f_deflatePending         .. + 0x210, read in s3/dis/a14.dis): the stream
     pointer stays in a0 (the failure code -2 waits in a3), *bits is stored BEFORE *pending, and *pending goes through
     the 32-bit fit test (srl 32 ; seqz ; add -1 ; or): with pend < 2^32 the stored word is pend and the return
     a2 & -5 is 0 = Z_OK. *)
  (* addi sp,-16 ; sd ra (the frame store: the four sides of the stack in view) ; li a3,-2 ; beqz a0 *)
  zstep. carve_frame 16%nat ST. unhide PVA. unhide SA. unhide PCK. unhide BCK. zstep.
  hide PVA. hide SA. hide PCK. hide BCK.
  zstep. zstep. brF_f K0. clear K0.
  (* BOTH: mv a4,a0 ; and a0,a0,7 ; bnez a0 -> unimp: the stream pointer is 8-aligned *)
  zstep. zstep. zstep. rewrite (land7_mod8 pv) by lia. brF_f KU0. clear KU0.
  (* BOTH: auipc ; ld GOT ; ld a6 = SHB ; add a0,a4,64 ; srl a5 ; add a5 ; lbu ; bnez ; ld zalloc ; beqz *)
  (* auipc ; ld GOT ; ld a5 = SHB ; add a4,a0,64 ; srl ; add ; lbu shadow(pv + 64) ; bnez ; ld zalloc ; beqz *)
  do 6 zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  (* zfree *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  (* mv a7,a0 ; add a0,a0,56 ; srl a6 ; add a6 ; lbu shadow(pv + 56) ; bnez ; ld state ; beqz *)
  (* BOTH: add a0,a4,56 ; srl a7 ; add a7 ; lbu shadow(pv + 56) ; bnez ; ld a5 = state ; beqz (no mv: three steps) *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  (* BOTH: and t0,a5,7 ; bnez t0 -> unimp: the state pointer is 8-aligned *)
  zstep. zstep. rewrite (land7_mod8 S) by lia. brF_f KU1. clear KU1.
  (* srl t0,a4,3 ; add ; lbu shadow(S) ; bnez ; ld state->strm ; beq t0,a7 (taken) *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_t K4. clear K4.
  (* add a4,a4,8 ; srl ; add ; lb shadow(S + 8) ; bnez ; lw status *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small st) by lia.
  (* BOTH: + 0xe4, after the status test (the ASan image: + 0xd4); a5 and t0 differ between the test's paths *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a5' t0' : word,
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 t0' x6 x7 x8 x9 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 pc) (Z_to_bv 64 bc)
                 (Z_to_bv 64 (-2)) (Z_to_bv 64 st) a5' (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 7))
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrAU.f_deflatePending + 0xe4)) fc None M0 (seg_rom psegs)))
  end.
  { intros a5' t0'.
    (* beqz a2 ; lbu shadow(pv + 56) ; bnez ; ld state ; lui ; addw ; add a3 = S + 5940 *)
    zstep. brF_f K5. clear K5.
    sh_rd SZP 7. zstep. zstep. if_false. zstep.
    (* BOTH: beqz a3 -> unimp ; and a4,a3,7 ; bnez -> unimp ; and a4,a2,3 ; bnez -> unimp: the state is not NULL and
       8-aligned, the *bits target 4-aligned; then lui ; addw ; add a3 = S + 5940 *)
    zstep. brF_f KU2. clear KU2.
    zstep. zstep. rewrite (land7_mod8 S) by lia. brF_f KU3. clear KU3.
    zstep. zstep. rewrite (land3A bc) by lia. brF_f KU4. clear KU4.
    zstep. zstep. zstep.
    (* srl a4,a3,3 ; add ; lb shadow(S + 5940) ; bnez ; srl a4,a2,3 ; add ; lb shadow(bc) ; lw bi_valid ; bnez *)
    zstep. zstep. sh_atx ESVS SVS S (S + 5940) 742. sh_rd SZS 742. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false.
    zstep. zstep. replace (Z.shiftr bc 3 + 2147450880) with (SVB + 0) by (unfold id in ESVB; rewrite ESVB; lia).
    pose proof (u8ro_read psegs _ _ _ 0 (Z_to_bv 8 r2) (wa (SVB + 0)) UBC eq_refl ltac:(lia) eq_refl) as RDBC.
    zstep. rewrite (A_flag.sxb_small r2) by (unhide R2; clear - R2; lia). zstep. rewrite (sx32_small bv) by lia. zstep.
    (* BOTH: the *bits target's check passed: at + 0x138 with a5 either untouched or the slow path's (bc & 7) + 3 *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
      assert (TAIL2 : forall a5'' : word,
        evtF psegs RNG Q
          (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 t0' x6 x7 x8 x9 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 pc) (Z_to_bv 64 bc)
                   (Z_to_bv 64 bv) (Z_to_bv 64 r2) a5'' (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 7))
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 (AddrAU.f_deflatePending + 0x138)) fc None M1 (seg_rom psegs)))
    end.
    { intros a5''.
      (* sw a3 = bi_valid, 0(a2) ; beqz a1 ; lbu shadow(pv + 56) ; bnez ; ld state ; add a0,a0,40 ; srl ; add ;
         lbu shadow(S + 40) ; bnez *)
      unhide BCK. unhide BCV. unhide BCS. unhide PCB. unhide DJB1. unhide DJB2. unhide DJB3. unhide DJB4. zstep.
      hide BCK. hide BCV. hide BCS. hide PCB. hide DJB1. hide DJB2. hide DJB3. hide DJB4. zstep. brF_f K6. clear K6.
      sh_rd SZP 7. zstep. zstep. if_false. zstep.
      (* BOTH: beqz a0 -> unimp ; and a2,a0,7 ; bnez -> unimp ; and a2,a1,3 ; bnez -> unimp: the state is not NULL and
         8-aligned, the *pending target 4-aligned; then add a0,a0,40 ; srl ; add *)
      zstep. brF_f KU5. clear KU5.
      zstep. zstep. rewrite (land7_mod8 S) by lia. brF_f KU6. clear KU6.
      zstep. zstep. rewrite (land3A pc) by lia. brF_f KU7. clear KU7.
      zstep. zstep. zstep. sh_atx ESVS SVS S (S + 40) 5. sh_rd SZS 5.
      zstep. zstep. if_false.
      (* srl a2,a1,3 ; add ; lb shadow(pc) ; ld pending ; bnez *)
      zstep. zstep. replace (Z.shiftr pc 3 + 2147450880) with (SVC + 0) by (unfold id in ESVC; rewrite ESVC; lia).
      pose proof (u8ro_read psegs _ _ _ 0 (Z_to_bv 8 r1) (wa (SVC + 0)) UPC eq_refl ltac:(lia) eq_refl) as RDPC.
      zstep. rewrite (A_flag.sxb_small r1) by (unhide R1; clear - R1; lia). zstep. zstep.
      (* BOTH: the *pending target's check passed: at + 0x188 with a3 either bi_valid or the slow path's (pc & 7) + 3 *)
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M2 _) =>
        assert (TAIL3 : forall a3'' : word,
          evtF psegs RNG Q
            (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 t0' x6 x7 x8 x9 (Z_to_bv 64 pend) (Z_to_bv 64 pc) (Z_to_bv 64 r1)
                     a3'' (Z_to_bv 64 r2) a5'' (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 7))
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                F (Z_to_bv 64 (AddrAU.f_deflatePending + 0x188)) fc None M2 (seg_rom psegs)))
      end.
      { intros a3''.
        (* srl a2,a0,32 ; seqz a2 ; add a2,a2,-1 ; or a0,a2,a0: pend < 2^32, so a2 = 0 and a0 = pend *)
        zstep. zstep. zstep. zstep.
        assert (E32 : Z.shiftr pend 32 = 0) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_small; lia).
        rewrite ?E32.
        change (Z.b2z (0 <? 1) + -1) with 0.
        change (0 mod 18446744073709551616) with 0.
        rewrite ?Z.lor_0_l.
        (* sw a0 = pending, 0(a1) ; and a0,a2,-5 ; ld ra ; add sp ; ret *)
        unhide PCK. unhide PCB. zstep. hide PCK. hide PCB. zstep.
        change (Z.land 0 18446744073709551611) with 0.
        zstep. zstep. release_frame FR ST sp.
        zstep.
        apply evtF_done.
        try (match goal with |- context [Z_to_bv 64 (?a + 16)] => replace (a + 16) with sp by lia end).
        eapply K; try eassumption.
        eapply A_dkitF.rt_cellsA_hiW; [exact RT | eassumption | eassumption |].
        repeat (apply Forall_cons; [cbn [fst]; lia|]). apply Forall_nil. }
      unhide R1. destruct R1 as [E1|(P8 & R1)].
      - subst r1. brF_f K7. clear K7. apply TAIL3.
      - brF_t K7. clear K7. zstep. zstep. zstep. rewrite LPC, P8, (blt3A r1 R1). apply TAIL3. }
    unhide R2. destruct R2 as [E2|(B8 & R2)].
    - subst r2. brF_f K6. clear K6. apply TAIL2.
    - brF_t K6. clear K6. zstep. zstep. zstep. rewrite LBC, B8, (blt3A r2 R2). apply TAIL2. }
  unfold drk_status_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  - (* 42: bltu taken ; li 666 ; beq not taken ; li 42 ; bne not taken ; j *)
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_f K6. clear K6. zstep. zstep. brF_f K7. clear K7.
    zstep. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - (* 666 *)
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_t K6. clear K6. apply TAIL.
Qed.

End Walk.
