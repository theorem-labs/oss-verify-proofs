(*                      EDITION 3 (            ;                  ), SUPERSEDES edition 2                                  
   COMMENT ONLY. In one 11-15 comment inside zc_zalloc_hookA_ok's proof, the verb after "amalloc_stmt" is now "allows":
   the old verb matched the brief's word check (grep -c, substring). The code is byte-identical to edition 2 after
   removing comments (                  ). *)
(* reloc14 1c721bff4a1e6e7d9540381bf0808c2b *)
(* unit-d            (the six zc contracts, item 0; my        price): zlib's own hooks zcalloc / zcfree on the set-17
   dsl ASan image, in A_hookStmt's footprint form, as ONE [zalloc hk items size] / [zfree hk b] of the model's
   [ZHooksD.hooksD req_zc garb] replay under zliftD (amallocD RESV) afreeD: the ASan twins of DU/Zc/ZcHookU, proved
   as pc-inflate's A_hookF proves the fa hooks. The bodies (asanB, set 17):
   - zcalloc ([a1115], 4 insns): a0 := (size * items) mod 2^32; j            
   -            ([a1115], 19 insns, frame 16):               () (A_allocinjDenyA); denied -> __errno_location() (tp - 164 =
     RERRNO_A) gets ENOMEM (an uninstrumented sw) and a0 = 0 back at the caller's ra; granted -> ra and s0 restored,
     the frame popped, and a tail call of malloc (AMALLOC_SYM) with the CALLER's ra, sp and s0. So malloc's unwinder
     trace is the caller's (AMalloc_iface.aunw at the caller's registers), and the pointer IS malloc's block (no
     header, the request req_zc items size).
   - zcfree ([a1115], 2 insns): mv a0,a1; j free: free with the caller's ra, sp and s0, on the block's own address.
   What differs from the fa hooks: the entry pcs; no header; the request; the trace is the caller's; the write set
   ZcHkStmtIA.zcXA =          's tick and errno (a denial's ENOMEM), so errno's cell is in the pre and the post and
   errno lies in a client range of the heap interface (the arms' ACI_ERRNO). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_hookStmt A_allocinjDenyA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHkStmtIA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).
Local Notation wz z := (Z_to_bv 64 z).

Definition A_ZCALLOC : Z := AddrA.f_zcalloc.     (** [a1115] *)
Definition A_ZCFREE : Z := AddrA.f_zcfree.       (** [a1115] *)

(* ===================================================================== *)
(** ** Kit                                                                *)
(* ===================================================================== *)
(** the unwinder's chain from [prev] reads only at or above [prev] when the frame pointer is not [prev + 8] *)
Lemma uchain_keep_aboveA : forall (m m' : mem) top pc prev frame k tr,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uchain m top pc prev frame k tr -> prev mod 8 = 0 -> frame <> prev + 8 ->
  (forall a, prev <= a < top -> m' (wa a) = m (wa a)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uchain m' top pc prev frame k tr.
Proof.
  intros m m' top pc prev frame k tr H P8 N8 HM.
  destruct (Z_le_gt_dec (prev + 16) frame) as [GE|LT].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uchain_frame; [exact H|]. intros a Ha. apply HM. lia.
  - destruct H as [prev' frame' k' Hn | prev' frame' k' fp ra H1 H2 H3 H4 B1 B2 Hra
                  | prev' frame' k' fp ra tr' H1 H2 H3 H4 B1 B2 Hra Hfp HC].
    + apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uc_stop. exact Hn.
    + exfalso. Z.div_mod_to_equations. lia.
    + exfalso. Z.div_mod_to_equations. lia.
Qed.

Lemma aunw_keep_aboveA : forall (m m' : mem) L RNG lo PC (sp s0 ra : word) tr,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw m L RNG lo PC sp s0 ra tr ->
  bv_unsigned sp mod 8 = 0 -> bv_unsigned s0 <> bv_unsigned sp + 8 ->
  (forall a, bv_unsigned sp <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L -> m' (wa a) = m (wa a)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw m' L RNG lo PC sp s0 ra tr.
Proof.
  intros m m' L RNG lo PC sp s0 ra tr H P8 N8 HM. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw in *.
  destruct H as [(H1 & UC & LEN & IN & R)|H2]; [left| right; exact H2].
  split; [exact H1|]. split; [|split; [exact LEN|split; [exact IN| exact R]]].
  eapply uchain_keep_aboveA; [exact UC| exact P8| exact N8| exact HM].
Qed.

(** zcalloc's request: (size * items) mod 2^32, at zlib's sizes the product itself *)
Lemma zc_reqA : forall items size, 0 <= items < 2^32 -> 0 <= size < 2^32 -> items * size < 2^32 ->
  req_zc items size = items * size.
Proof.
  intros items size HI HS HN. unfold req_zc, ZIface.mul32, ZIface.wrap32.
  change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. nia.
Qed.

(* ===================================================================== *)
(** ** The statements                                                     *)
(* ===================================================================== *)
Section ZcHookA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Variable garb : Z -> Z -> Z.

  (** errno's cell in a client range of the heap interface (the arms' ACI_ERRNO) *)
  Definition zc_ci_errnoA : Prop := exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.

  (** [zc_zalloc_hookA]'s post; [r] = (the zmodel's answer, d'). Back at ra with a0 = the grant's address (NULL when
      denied), the caller's sp / s0 / callee-saved registers kept; the tick advanced once; a grant's block [b] = the
      tick, at the FRONT of the table, its heap block at the front of the list, its body cells (no header);          's
      cells at d'; errno's cell (ENOMEM on a denial); every client address but ZcHkStmtIA.zcXA kept *)
  Definition zc_zalloc_postA (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB : list ablock) (sp lo items size : Z) (m : mem)
      (r : option (N * (Z -> Z)) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(o, d') := r in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (nb : list (N * (aptrA * Z)))
           (NL : list ablock),
      ms' = MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1
                    (wz (match NL with [blk] => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr blk | _ => 0 end))
                    a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegs)
      (* the D-state: the replay's grant prepended, one tick, nothing else *)
      /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (DslBytes.m32 (d_alloc_n d + 1))
      /\ match o with
         | None => nb = [] /\ NL = []
         | Some (b, _) => b = Z.to_N (d_alloc_n d)
                          /\ exists p A, nb = [(b, (p, req_zc items size))] /\ NL = [HB p A (req_zc items size)]
         end
      (* the heap: the grant's block joins at the front; its body and footprint *)
      /\ AHEAPa L RNG' (psa_m s') (NL ++ LB) m' /\ psa_so s' = psa_so s
      /\ (forall blk, In blk NL ->
            (exists body, rw_cells psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr blk)
                            [CB (Z.to_nat (items * size)) body])
            /\ rng RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr blk) (req_zc items size)
            /\ rng RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr blk))
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen (req_zc items size + 7)))
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      /\ mem_inv psegs m' /\ stk psegs m' lo sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m'
      /\ (exists errv', rw_cells psegs m' RERRNO_A [C4 errv'])
      /\ hpresA CI LB sp ZcHkStmtIA.zcXA m m'.

  (** [zc_zalloc_hookA]: zcalloc(opaque, items, size) = ONE [zalloc hk items size] of the model under zliftD at
      req_zc. The unwinder premise is malloc's at the CALLER's registers (zcalloc and            tail-call it) *)
  Definition zc_zalloc_hookA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB : list ablock) (m : mem)
           (ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (sp lo items size : Z) (tr : list Z),
      AHEAPa L RNG (psa_m s) LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV -> hook_ciA CI ->
      zc_ci_errnoA ->
      mem_inv psegs m -> stk psegs m lo sp -> ATOP + 4096 <= lo ->
      lo <= sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK -> sp mod 16 = 0 ->
      sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
      (* the unwinder at malloc: the caller's frame chain (zcalloc and            tail-call it) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw m L RNG lo
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC (wz sp) s0 ra tr ->
      bv_unsigned s0 <> sp + 8 -> 4096 <= bv_unsigned ra ->
      bv_unsigned ra <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m -> (exists errv, rw_cells psegs m RERRNO_A [C4 errv]) ->
      (*          's statics and the schedule *)
      aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      (* zlib's uInt arguments, and the malloc request amalloc_stmt allows *)
      0 <= items < 2^32 -> 0 <= size < 2^32 -> 1 <= items * size <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX ->
      (* the footprint: the stack from the run's floor to its top, the image *)
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req_zc garb (fun hk => zalloc hk items size) d) s
        (zc_zalloc_postA ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG d s LB sp lo items size m)
        (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 a0 (wz items) (wz size)
                 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz A_ZCALLOC) fc None m (seg_rom psegs)).

  (** [zc_zfree_hookA]: zcfree(opaque, address A of block b) = ONE [zfree hk b] under zliftD at req_zc, for a block
      [b] of the D-state's table whose model pointer [p] is the heap block (HB p A n); A_hookStmt's zfree post *)
  Definition zc_zfree_hookA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB : list ablock) (m : mem)
           (ra gp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (sp lo A n rq : Z) (b : N) (p : aptrA) (tr : list Z),
      AHEAPa L RNG (psa_m s) LB m -> In (HB p A n) LB -> blk_lookup b (d_blocks d) = Some (p, rq) ->
      mem_inv psegs m -> stk psegs m lo sp -> ATOP + 4096 <= lo ->
      lo <= sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK ->
      sp mod 16 = 0 -> sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
      (* the unwinder at free: the caller's frame chain (a tail call), as afree_stmt asks *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw m L RNG lo
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC (wz sp) s0 ra tr ->
      bv_unsigned s0 <> sp + 8 -> 4096 <= bv_unsigned ra ->
      bv_unsigned ra <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m ->
      rng RNG lo (sp - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req_zc garb (fun hk => zfree hk b) d) s
        (zfree_hook_postA AI ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG d s LB p b sp lo m)
        (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 a0 (wz A)
                 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz A_ZCFREE) fc None m (seg_rom psegs)).
End ZcHookA.

(* ===================================================================== *)
(** ** The proofs                                                         *)
(* ===================================================================== *)
Section ZcHookAProof.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Variable garb : Z -> Z -> Z.

  Theorem zc_zfree_hookA_ok : zc_zfree_hookA AI RESV garb.
  Proof.
    unfold zc_zfree_hookA.
    intros L RNG d s LB m ra gp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      sp lo A n rq b p tr HA INB LK MI ST LOA LOS SP16 STOP UNW S0N RA4 RAN RT FSTK FIMG.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (SPR : 0 <= sp <= 2 ^ 47)
      by (destruct ST as [? _]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK in LOS; lia).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK in LOS.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    (* the model: getD ; hooksD's zfree logs ZF b ; the replay frees b's block and drops it ; the tick is kept *)
    unfold zliftD. apply A_zallocA.implMDA_getD.
    cbn [zfree hooksD zg_tick zg_sched32 zg_cfg zg_log rev app replayD].
    (* mv a0,a1 ; j free *)
    apply A_zallocA.implMDA_prefix.
    unfold A_ZCFREE.
    zstep. zstep.
    apply evtF_done.
    (* the replay of ZF b: getD ; b's entry ; free its pointer ; drop it *)
    eapply (A_hookF.implMDA_bindD RNG _ _ d s (fun pr s' RNG' ms' => snd pr = sd_blocks d (blk_remove b (d_blocks d))
      /\ psa_so s' = psa_so s
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.afree_post CI AHEAPa L RNG
           ra (wz sp) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (psa_m s) LB p lo m
           (psa_m s') RNG' ms')).
    { apply A_zallocA.implMDA_getD. cbv beta. rewrite LK.
      eapply (A_zallocA.implMDA_liftP_bind RNG (afreeD p) _ d s
                (fun (u : unit) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => psa_so s' = psa_so s
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.afree_post CI AHEAPa L RNG
                        ra (wz sp) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (psa_m s) LB p lo m
                        (psa_m s') RNG' ms')).
      - apply A_hookF.implMDA_afree.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.implF_epost_mono.
        + eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_free AI L RNG
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (psa_m s) LB p A n lo tr);
            rewrite ?unsigned_lit by lia;
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK.
          all: first [ exact HA | exact INB | exact MI | exact ST | exact UNW | exact S0N | exact RA4 | exact RAN
                     | exact FSTK | reflexivity | (f_equal; lia) | lia ].
        + cbv beta. intros r RNG' ms' PO. split; [reflexivity| exact PO].
      - intros [] s' RNG' ms' [SOE PO]. apply A_zallocA.implMDA_modify_ret. apply evtF_done. cbn [fst snd].
        split; [reflexivity|]. split; [exact SOE| exact PO]. }
    intros u d1 s' RNG' ms' (E & SOE & PO). cbn [snd] in E. subst d1.
    destruct PO as (LE & t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2
                    & EMS & MI2 & ST2 & HPR & HA2).
    subst ms'.
    change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs) in *.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in MI2, ST2.
    rewrite unsigned_lit in HPR, ST2 by lia.
    apply A_zallocA.implMDA_modify_ret. apply evtF_done.
    unfold zfree_hook_postA. cbv beta iota.
    split; [exact LE|].   (* release path: afree_post's AFpZone.fpk *)
    do 16 eexists.
    split; [reflexivity|].
    split; [apply A_hookF.sd_alloc_n_selfA|].
    split; [exact HA2|]. split; [exact SOE|]. split; [exact MI2|]. split; [exact ST2|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA2 RT)|].
    exact HPR.
  Qed.

  Theorem zc_zalloc_hookA_ok : zc_zalloc_hookA AI RESV garb.
  Proof.
    unfold zc_zalloc_hookA.
    intros L RNG d s LB m ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      sp lo items size tr HA RV CIH CIE MI ST LOA LOS SP16 STOP UNW S0N RA4 RAN RT (errv & ERR) AEF SCH AN CFG HI HS HN
      FSTK FIMG.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in LOS.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
    destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT.
    destruct CIH as ((ivf & Hivf & Fv1 & Fv2) & (iva & Hiva & Av1 & Av2) & (ivx & Hivx & Xv1 & Xv2)).
    unfold PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX in Av1, Av2, Xv1, Xv2.
    destruct CIE as (ive & Hive & Ev1 & Ev2).
    unfold RERRNO_A in ERR, Ev1, Ev2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX in HN.
    assert (RQ : req_zc items size = items * size) by (apply zc_reqA; lia).
    pose proof (munch_refl [(sp - 16, sp); (RERRNO_A, RERRNO_A + 4)] m) as MU. unfold RERRNO_A in MU.
    pose proof (wmono_refl psegs m) as WM.
    (* the model's head: getD, then hooksD's zalloc at the D-state's tick *)
    unfold zliftD. apply A_zallocA.implMDA_getD.
    cbn [zalloc hooksD zg_tick zg_sched32 zg_cfg zg_log].
    apply A_zallocA.implMDA_prefix.
    unfold A_ZCALLOC.
    (* zcalloc: mul a0,a2,a1 ; slli a0,a0,32 ; srli a0,a0,32 ; j            *)
    zstep. zstep. zstep. zstep.
    (*             addi sp,-16 ; sd ra,8(sp) ; sd s0,0(sp) ; mv s0,a0 *)
    zstep. carve_frame 16%nat ST. zstep. zstep. zstep.
    (* jal                *)
    zstep.
    eapply evtF_cut.
    { eapply aef_alloc_deny_specA; [exact AR | exact NC | exact EL | exact EXT | exact SCH | exact AN
                                   | apply A_hookF.sched_ext_okA; exact CFG | exact MI | exact FIMG]. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mD & E1 & MUD & WMD & MID & NCD).
    subst ms1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    unfold PAEF_BLOCK in MUD, NCD.
    (* the facts at the call carried across               's munch (the tick cell only) *)
    assert (ST2 : stk psegs mD lo (sp + -16)) by (eapply stk_transport_disjoint; [exact ST| exact MUD| exact WMD| cbn; lia]).
    assert (AR2 : rw_cells psegs mD AddrA.d_tramp_armed [C1 (Z_to_bv 8 1)])
      by (eapply rw_cells_transport; [exact AR| exact MUD| exact WMD| cbn; lia]).
    match type of EL with rw_cells _ _ ?X ?cs =>
      assert (EL2 : rw_cells psegs mD X cs) by (eapply rw_cells_transport; [exact EL| exact MUD| exact WMD| cbn; lia]) end.
    (*               (edition 2): the 4096-byte cell's size by change, not cbn on the unary nat 4096 (2.4 s u) *)
    match type of EXT with rw_cells _ _ ?X ?cs =>
      assert (EXT2 : rw_cells psegs mD X cs)
        by (eapply rw_cells_transport; [exact EXT| exact MUD| exact WMD|
              first [ (change (Z.of_nat (cells_size [CB 4096%nat _])) with 4096%Z; cbn; lia) | (cbn; lia) ] ]) end.
    match type of FR with rw_cells _ _ ?X ?cs =>
      assert (FR2 : rw_cells psegs mD X cs) by (eapply rw_cells_transport; [exact FR| exact MUD| exact WMD| cbn; lia]) end.
    match type of ERR with rw_cells _ _ ?X ?cs =>
      assert (ERR2 : rw_cells psegs mD X cs) by (eapply rw_cells_transport; [exact ERR| exact MUD| exact WMD| cbn; lia]) end.
    clear AR EL EXT FR ST ERR.
    pose proof (A_hookF.munch_app2A _ _ _ _ _ MU MUD) as MUA. pose proof (wmono_trans psegs _ _ _ WM WMD) as WMA.
    clear MU MUD WM WMD. cbn [app] in MUA.
    (* the heap at mD: the frame, errno and the tick are client ranges of the heap interface *)
    assert (HAD : AHEAPa L RNG (psa_m s) LB mD).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG (psa_m s) LB m mD _ HA MUA WMA _).
      cbn [app]. constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd].
      - left; left; lia.
      - left; right; left. exists ive. split; [exact Hive| lia].
      - left; right; left. exists iva. split; [exact Hiva| lia]. }
    destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:BIT.
    - (* DENIED: beqz not taken ; jal __errno_location (mv a0,tp ; addi a0,a0,-164 ; ret) ; li a1,12 ; sw a1,0(a0) *)
      cbn [Z.b2z].
      zstep. brF_f Br. clear Br.
      zstep. zstep. zstep. zstep.
      replace (RATP_A + -164) with RERRNO_A by (vm_compute; reflexivity). unfold RERRNO_A.
      (* li a1,12 ; sw a1,0(a0): ENOMEM to errno ; li a0,0 ; ld ra ; ld s0 ; addi sp,16 ; ret *)
      zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR2 ST2 sp. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mE _) => rename mE into mE' end.
      (* the heap at the end: the errno store is inside the same client ranges *)
      assert (HAE : AHEAPa L RNG (psa_m s) LB mE').
      { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG (psa_m s) LB m mE' _ HA MUA WMA _).
        constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd].
        - left; left; lia.
        - left; right; left. exists ive. split; [exact Hive| lia].
        - left; right; left. exists iva. split; [exact Hiva| lia]. }
      apply evtF_done.
      cbn [rev app zg_log replayD].
      apply A_hookF.implMDA_ret_then. apply A_zallocA.implMDA_modify_ret. apply evtF_done.
      unfold zc_zalloc_postA. cbv beta iota.
      split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl|].
      do 15 eexists. exists (@nil (N * (aptrA * Z))), (@nil ablock).
      split; [reflexivity|].
      split; [cbn [app]; rewrite A_hookF.sd_blocks_idA; reflexivity|].
      split; [split; reflexivity|].
      split; [cbn [app]; exact HAE|].
      split; [reflexivity|].
      split; [intros ? []|].
      split.
      { unfold aef_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n].
        split; [exact AR2|]. split; [exact NCD|]. split; [exact EL2|]. exists rest. split; [exact RL| exact EXT2]. }
      split; [exact MID|]. split; [exact ST2|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HAE RT)|].
      split; [eexists; unfold RERRNO_A; exact ERR2|].
      intros a Ha HC HX. unfold ZcHkStmtIA.zcXA, PAEF_BLOCK, RERRNO_A in HX.
      destruct (A_zallocA.client_lo AI _ _ _ _ _ _ _ HA HC) as [HS'|HS'];
        (split; [apply MUA; rewrite wa_unsigned by lia; cbn [outside app]; repeat split; try exact I; lia| apply WMA]).
    - (* GRANTED: beqz taken ; mv a0,s0 ; ld ra ; ld s0 ; addi sp,16 ; j malloc (the caller's ra, sp and s0) *)
      cbn [Z.b2z].
      zstep. brF_t Br. clear Br.
      zstep. zstep. zstep. zstep. release_frame FR2 ST2 sp. zstep.
      apply evtF_done.
      cbn [rev app zg_log replayD].
      assert (EA0 : Z.land (size * items) 4294967295 = req_zc items size)
        by (unfold req_zc, ZIface.mul32, ZIface.wrap32; rewrite Z.mul_comm; reflexivity).
      rewrite EA0.
      set (RQV := req_zc items size) in *.
      (* malloc's unwinder premise at mD: the stack at and above sp is the caller's *)
      assert (UNWD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw mD L RNG lo
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC (wz sp) s0 ra tr).
      { eapply aunw_keep_aboveA; [exact UNW| rewrite unsigned_lit by lia; Z.div_mod_to_equations; lia
                                 | rewrite unsigned_lit by lia; exact S0N|].
        intros a Ha. rewrite unsigned_lit in Ha by lia.
        apply MUA. rewrite wa_unsigned by lia. cbn [outside app]. repeat split; try exact I; lia. }
      (* malloc's post at the call's registers *)
      pose (MP := fun (st' : astate) (RNG' : footprint) (ms' : machine_state) (p : aptrA) =>
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.amalloc_post CI AHEAPa L RNG
          ra (wz sp) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          F fc (psa_m s) LB RQV lo mD (st', Some p) RNG' ms').
      eapply (A_hookF.implMDA_bindD RNG _ _ d s (fun pr s' RNG' ms' => exists p,
        snd pr = sd_blocks d ((Z.to_N (d_alloc_n d), (p, RQV)) :: d_blocks d) /\ psa_so s' = psa_so s
        /\ MP (psa_m s') RNG' ms' p)).
      { eapply (A_zallocA.implMDA_liftP_bind RNG (amallocD RESV RQV) _ d s
                 (fun (r : option aptrA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
                    match r with
                    | Some p => psa_so s' = psa_so s /\ MP (psa_m s') RNG' ms' p
                    | None => False
                    end)).
      { apply implMDA_amalloc.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.implF_epost_mono.
        - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_malloc AI L RNG
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (psa_m s) LB RQV lo tr RESV);
            rewrite ?unsigned_lit by lia;
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX.
          all: first [ exact HAD | exact MID | exact ST2 | exact RV | exact UNWD | exact S0N | exact RA4 | exact RAN
                     | reflexivity
                     | (eapply rng_sub; [exact FSTK| lia| lia])
                     | (Z.div_mod_to_equations; lia) | lia ].
        - intros [st' r] RNG' ms' PO. destruct r as [p|]; [|exact I]. cbn [fst snd]. split; [reflexivity| exact PO]. }
      { intros r s' RNG' ms' HQ1. destruct r as [p|]; [|contradiction]. destruct HQ1 as [SOE PO].
        apply A_zallocA.implMDA_modify_ret. apply evtF_done. exists p. split; [reflexivity|]. split; [exact SOE| exact PO]. } }
      (* after malloc, back at the caller: the new block A of RQV bytes *)
      intros u d1 s' RNG' ms' (p & E & SOE & PO). unfold MP in PO. clear MP.
      destruct PO as (LE & t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2
                      & EMS & MI2 & ST3 & HPR & RR).
      subst ms'. cbn [snd] in RR, E. subst d1.
      destruct RR as (A & junk2 & EA & BR & HA2 & BLK & RA & RAS & _). subst a0m.
      apply A_zallocA.implMDA_modify_ret.
      change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in MI2, ST3, BLK.
      rewrite unsigned_lit in HPR, ST3 by lia.
      (* what malloc kept: every client address at the caller's sp *)
      assert (KP : forall x, 0 <= x < 2^64 ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp x ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs mD m2 x)
        by (intros x Hx HC; destruct (HPR x Hx HC) as [E2 W2]; apply A_zallocA.rd_keep_eq; [exact E2| exact W2]).
      assert (AR3 : rw_cells psegs m2 AddrA.d_tramp_armed [C1 (Z_to_bv 8 1)])
        by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep psegs mD m2 _ _ AR2);
            intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| right; left; exists iva; split; [exact Hiva| lia]]).
      match type of NCD with rw_cells _ _ ?X ?cs =>
        assert (NC3 : rw_cells psegs m2 X cs)
          by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep psegs mD m2 _ _ NCD);
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| right; left; exists iva; split; [exact Hiva| lia]]) end.
      match type of EL2 with rw_cells _ _ ?X ?cs =>
        assert (EL3 : rw_cells psegs m2 X cs)
          by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep psegs mD m2 _ _ EL2);
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| right; left; exists iva; split; [exact Hiva| lia]]) end.
      match type of EXT2 with rw_cells _ _ ?X ?cs =>
        assert (EXT3 : rw_cells psegs m2 X cs)
          by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep psegs mD m2 _ _ EXT2);
              (*               (edition 2): the 4096-byte cell's size by change, not cbn (2.4 s u) *)
              intros x Hx;
              first [ change (Z.of_nat (cells_size [CB 4096%nat _])) with 4096%Z in Hx | cbn [cells_size csize Nat.add] in Hx ];
              apply KP; [lia| right; left; exists ivx; split; [exact Hivx| lia]]) end.
      match type of ERR2 with rw_cells _ _ ?X ?cs =>
        assert (ERR3 : rw_cells psegs m2 X cs)
          by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep psegs mD m2 _ _ ERR2);
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| right; left; exists ive; split; [exact Hive| lia]]) end.
      clear AR2 NCD EL2 EXT2 ERR2 KP.
      (* the post *)
      apply evtF_done. unfold zc_zalloc_postA. cbv beta iota.
      split; [exact LE|].
      do 15 eexists. exists [(Z.to_N (d_alloc_n d), (p, RQV))], [HB p A RQV].
      split; [reflexivity|].
      split; [reflexivity|].
      split; [split; [reflexivity| exists p, A; split; reflexivity]|].
      split; [cbn [app]; exact HA2|].
      split; [exact SOE|].
      split.
      { intros blk [<-|[]]. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr].
        split; [exists junk2; rewrite <- RQ; exact BLK|]. split; [exact RA| exact RAS]. }
      split.
      { unfold aef_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks].
        split; [exact AR3|]. split; [exact NC3|]. split; [exact EL3|]. exists rest. split; [exact RL| exact EXT3]. }
      split; [exact MI2|]. split; [exact ST3|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA2 RT)|].
      split; [eexists; unfold RERRNO_A; exact ERR3|].
      (* what the caller keeps: the stores before malloc (the frame, the tick), then malloc *)
      intros a Ha HC HX. unfold ZcHkStmtIA.zcXA, PAEF_BLOCK, RERRNO_A in HX.
      pose proof (A_zallocA.client_lo AI _ _ _ _ _ _ _ HA HC) as HS'.
      destruct (HPR a Ha HC) as [E2 W2].
      assert (E01 : mD (wa a) = m (wa a))
        by (apply MUA; rewrite wa_unsigned by lia; cbn [outside app]; repeat split; try exact I; lia).
      split; [rewrite E2, E01; reflexivity|].
      intros W0. apply W2. apply WMA. exact W0.
  Qed.
End ZcHookAProof.
