(*                        (          ,                , claim                   ): the r2 UBSan (DU) twin of my                text
   (md5             ), same module and lemma names (   ), made by                            in          's DU PA_supd conventions:
   the D17b/DU modules (AddrU, DUImg, DU RMalloc*, StdioFiles, RDriver_iface, RMalloc_ifaceP, DU Tr2 vocabulary, DU Tr2/Sp
   twins, DU Tr2/LibRepP), D17b/DU/Sp/USpPres for PSpPres,       's DU ZdStmtDU / ZdStmt2DU; pactx_ok with 6 names (no C1
   conjunct in DU); pconsts_transport with the three DU band facts; PVO = 504. The DP header follows. *)
(*                        (          ,                , claim                ): r2 port of 11-15 D17b/DP/Sp/PA_defslotO.v
   (w2 text, md5         ) to D17b/DP/Tr2/Sp/PA_defslotO.v (RULING      same module and lemma names). Changes only: the imports
   (Tr2/PSpFrame, Tr2/ArmStmtP, Tr2/LibRepP         , Tr2/Sp PA_fr_lib / PA_lib / PA_minv / PA_model, my Tr2/Sp/PA_refileOG,
         's Tr2/Sp/ZdStmtDP / ZdStmt2DP). The comments below are the 11-15 text. *)
(*        (                ), seat of              on loan to             ,             PA_defslotO, edition d1: A SHARED
   text of the ORIGINAL (no-patch) plain image, the O style: ONE lemma, `def_slot_lowO`: a K_DEF slot of an opened
   invariant gives its stream's representation, its lib_arena block (payload at +16, at least 16 + 112 bytes, below
   ATOP, apart from the image) and its footprint's intervals below ATOP and apart from the image.
   EDITION d1 = d0 (        ) WITH ONE CONJUNCT KEPT IN THE CONCLUSION (unit-d's remark,             's ruling, the
   lead's block ..-2329): `In sblk (pay_arena LA)`, the fact slot_rep gives and d0's proof weakened away, stands FIRST
   inside the existential, before `In sblk (lib_arena LA)` (which stays): an O re-file by LibRepP.lu_same gives
   slot_rep back from it (unit-d's arms 5 and 6). One proof line changed (`exact INsblk` for the new conjunct). A
   caller's pattern takes one name more: (SREP & (sblk & INpay & INlib & EPV & SZ & B1 & B2 & B4 & B5) & SIV).
   BUT FOR THAT CONJUNCT IT IS `def_slot_low4` OF MY PLAIN ARM 4 TOP (Orig/DP/Sp/P_dparams.v, edition t12         ),
   STATEMENT AND PROOF, under an arm-free name (the lead's block ..-2301: one owner per lemma; plain arms 5, 6, 9, 8, 13
   cite it); it is the patched plain arm's DP/Sp/A4P.def_slot_low4P restated over LibRepP r2b. Nothing of arm 4 stands
   here: a Section over the abstract srep_def srep_inf trep tfp, no Section hypothesis.
   Requires: the header of my PA_refileOG (g0         ) less what this lemma does not use (ZtInvU, Permutation,
   PA_supd, PA_supdS, ArmGrowP), and PA_refileOG itself for `blk_ivls_forallG`.
   A TRIAL TEXT, UNREAD. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZdStmtDU ZdStmt2DU.   (* ZSTRM_SIZE, strm_ivls *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_refileOG.   (* blk_ivls_forallG, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section DefSlotO.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).

  (** a K_DEF slot of an opened invariant: its stream's representation, its block, its footprint below ATOP (the patched
      A4P.def_slot_low4P, restated) *)
  Lemma def_slot_lowO : forall F (d : DS) st m c LA LBL HA slot z ds hn pv,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIBX m d (pws c) LA LBL HA -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
    srep_def m (bmap (d_blocks d) LBL) HA pv z ds
    /\ (exists sblk, In sblk (pay_arena LA) /\ In sblk (lib_arena LA) /\ pv = blk_addr sblk + 16 /\ 16 + 112 <= blk_size sblk
                     /\ 0 < blk_addr sblk /\ blk_addr sblk mod 16 = 0 /\ blk_addr sblk + blk_size sblk <= ATOP
                     /\ (blk_addr sblk + blk_size sblk <= AddrU.img_lo \/ AddrU.img_hi <= blk_addr sblk))
    /\ Forall (fun iv : Z * Z => 0 <= fst iv /\ snd iv <= ATOP /\ (snd iv <= AddrU.img_lo \/ AddrU.img_hi <= fst iv))
              (strm_ivls (bmap (d_blocks d) LBL) pv ds).
  Proof.
    intros F d st m c LA LBL HA slot z ds hn pv HP LRX SLT NTH PWSL.
    pose proof (LibRepP.lux_slot_rep LRX) as SL.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SL (N.to_nat slot) SLT') as SR. unfold slot_rep in SR.
    rewrite nthN_nth in NTH. rewrite nthN_nth in PWSL. rewrite NTH, PWSL in SR. cbn [h_kind h_p kind_of] in SR.
    destruct SR as (_ & _ & ILA & SREP).
    destruct ILA as (sblk & INsblk & EPV & SBSZ). change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ.
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (SB1 & SB2 & SB3 & SB4 & SB5).
    split; [exact SREP|]. split.
    - exists sblk. split; [exact INsblk|]. split; [exact (LibRepP.pay_arena_sub _ _ INsblk)|]. split; [lia|]. split; [lia|]. repeat split; assumption.
    - unfold strm_ivls. constructor.
      + cbn [fst snd]. unfold ZSTRM_SIZE. clear -EPV SBSZ SB1 SB4 SB5. lia.
      + apply PA_refileOG.blk_ivls_forallG. intros b blk Hb E.
        assert (IN0 : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact E).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN0) as (R1 & _ & _ & R4 & R5). cbn [fst snd]. clear -R1 R4 R5. lia.
  Qed.
End DefSlotO.
