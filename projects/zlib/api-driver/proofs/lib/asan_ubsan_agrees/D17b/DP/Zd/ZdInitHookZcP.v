(* mmap-port (C2p,            deflateInit2_ at a hook kind on the PLAIN image, mapped one to one from        's
   generic C2 files): the P twin of        's                       (env39 draft, md5         ), by        's                  
   (the image's modules and names);        's comment follows as the U text. NEW. *)
(* (U) unit-d (C2,           ): the zc instance of             's DU/Zd/ZdInitHookU (deflateInit2_ LAYER C, part 1), for
   ZcHkStmtU.deflateInit2_zcU. One zalloc call at the REPLAY level when the stream's zalloc is zlib's zcalloc
   (compress2 leaves it 0, so deflateInit2_ installs it): the model logs ZD tick (a denial: no replay step) or
   ZA tick (req_zc items size) (a grant: one raw_malloc and the block joins the replay's table), the schedule bit
   deciding; the machine runs zcalloc from its entry to its return (DU/Zc/ZcHookZaP's zc_zalloc_denied / _granted).
   Against the fa form: the pointer is the block itself (ZC_HDR = 0, no size header), the write set is zc_X, and a
   denial leaves errno existential. Made from ZdInitHookU by unit-d               , then edited by hand. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import HookP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import HookRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcHookZaP.   (* zc_X and the zc hook contracts: qualified *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the zc hooks put no header before the block: the pointer zcalloc returns is the block's address *)
Definition ZC_HDR : Z := 0.

(** the event hooksD logs for one zalloc at tick i: a denial or a grant *)
Definition zev_of (bit : bool) (i items size : Z) : zev :=
  if bit then ZD i else ZA (Z.to_N i) (req_zc items size).

(** the replay's table after a grant of tick i *)
Definition d_grant (d : DS) (i : Z) (q : bptr) (req : Z) : DS := sd_blocks d ((Z.to_N i, (q, req)) :: d_blocks d).

Section C.
  Context {rc : runConstT}.
  Hypothesis ZAD : ZcHookZaP.zc_zalloc_denied.
  Hypothesis ZAG : ZcHookZaP.zc_zalloc_granted.

  Lemma di_za : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev) (d dd : DS) (st : PState)
      (LB : list block) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo ab items size : Z) (errv : word) (b : bool),
    hook_preR dd st LB m errv ra sp tp fc lo ab -> aef_bit (d_sched32 dd) (sched_ext (d_cfg dd)) (d_alloc_n dd) = b ->
    0 <= items < 2^32 -> 0 <= size < 2^32 -> items * size < 2^32 ->
    (b = true ->
     forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
            (errv' : word),
       frm0 fc' -> RHEAP st LB m' -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick dd) ->
       mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) -> rw_cells psegs m' RERRNO [C4 errv'] -> rauxv_ok m' ab ->
       rpres LB (bv_unsigned sp) ZcHookZaP.zc_X m m' ->
       implM psegs (replayD raw_malloc raw_free rest d) st Q
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             FR' (ret_pc ra) fc' None m' (seg_rom psegs))) ->
    (b = false ->
     forall (q : bptr) (st' : PState) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word)
            (fc' : bv 32) (m' : mem) (errv' : word) (A : Z) (body : list byte),
       frm0 fc' -> RHEAP st' ((q, A, req_zc items size) :: LB) m' -> ps_so st' = ps_so st ->
       rw_cells psegs m' (A + ZC_HDR) [CB (Z.to_nat (items * size)) body] ->
       aef_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick dd) ->
       mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) -> rw_cells psegs m' RERRNO [C4 errv'] -> rauxv_ok m' ab ->
       rpres LB (bv_unsigned sp) ZcHookZaP.zc_X m m' ->
       implM psegs (replayD raw_malloc raw_free rest (d_grant d (d_alloc_n dd) q (req_zc items size))) st' Q
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (A + ZC_HDR)) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             FR' (ret_pc ra) fc' None m' (seg_rom psegs))) ->
    implM psegs
      (replayD raw_malloc raw_free
         (zev_of b (d_alloc_n dd) items size :: rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrP.f_zcalloc) fc None m (seg_rom psegs)).
  Proof.
    intros until b. intros HPR HB I0 S0 IS KD KG. subst b.
    destruct (aef_bit (d_sched32 dd) (sched_ext (d_cfg dd)) (d_alloc_n dd)) eqn:GB; cbn [zev_of replayD].
    - (* denied: no replay step *)
      apply implM_prefix'.
      eapply evt_cut; [eapply ZAD; [exact HPR | exact I0 | exact S0 | exact IS | exact GB] |].
      cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                            & errv' & E & FRM' & HP' & AEF' & MI' & ST' & ERR' & AUX' & RP').
      subst ms'. apply evt_done.
      exact (KD eq_refl _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR' fc' m' errv' FRM' HP' AEF' MI' ST' ERR' AUX' RP').
    - (* granted: one raw_malloc, the block joins the replay's table *)
      apply implMD_bind_cps.
      eapply implMD_liftP; [eapply ZAG; [exact HPR | exact I0 | exact S0 | exact IS | exact GB] |].
      cbv beta. intros r st3 ms3 HR. destruct r as [q|]; [| apply evt_done; apply implMD_unr].
      eapply evt_cut; [exact HR |]. cbv beta.
      intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & errv'
                  & A & E & FRM' & HP' & SO' & (body & BODY) & AEF' & MI' & ST' & ERR' & AUX' & RP').
      subst ms4. apply evt_done. cbn [fst snd]. apply implM_modify_seq. cbv beta.
      assert (BODY' : rw_cells psegs m' (A + ZC_HDR) [CB (Z.to_nat (items * size)) body])
        by (unfold ZC_HDR; rewrite Z.add_0_r; exact BODY).
      replace (Z_to_bv 64 A) with (Z_to_bv 64 (A + ZC_HDR)) by (unfold ZC_HDR; rewrite Z.add_0_r; reflexivity).
      exact (KG eq_refl q st3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR' fc' m' errv' A body FRM' HP' SO' BODY' AEF' MI' ST' ERR'
               AUX' RP').
  Qed.
End C.
