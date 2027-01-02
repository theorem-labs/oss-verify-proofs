(* RETARGET r1 (                      ,                         , for            ;                   ): D17b/DUAU/Tr2/Sp/A_zallocAW.v =
   the 11-15 ASan+UBSan text D17b/Both/DUA/Sp/A_zallocAW.v (unreplayed copy                      , md5         , 0 replay lines;
       ), the walk of dsl_zalloc on the image, carried to the r2 ASan+UBSan pin (            82286177). Module paths as
   A_sitesA's header. Image values: every pc was already AddrA.f_<sym> + off (now AddrAU.f_<sym> + off; the build steps the AU
   r2 dsl_zalloc instruction by instruction); the image bounds by name (                  +                         ):
           -> AddrAU.img_lo, the image length          -> AddrAU.img_hi - AddrAU.img_lo,          -> AddrAU.img_hi, and the
   11-15 img_hi written in decimal (       ,    ) -> AddrAU.img_hi. The hex in the original header below is 11-15 addresses in a
   comment. No statement changed. The PROOF changed for the      gate (the 11-15 text builds here in 179 s u with a 19 s u
   sentence), each change marked RETARGET r1 in the text: lia_dj / zlia (lia without the context's disjunctions and
   negations first, then with one, then as before), every Section lia -> lia_dj; the frame's own footprint facts RFR0 / RFR;
   A0e (img_hi <= A); SVAB (SVB and SAB as one disjunction); disjunctions hidden (djh) around steps that need none; V's and
   the block's shadow facts hidden across the stores and read back from m3 through the munch MU2; notin_frh2 and
   notin_pre + notin_case (hinted cases, one sentence per case, the case's own division bounds by zdw_div_bounds); the Qed split at the __asan_memset return (f_dsl_zalloc +
   0xac) into the Section lemma dsl_zalloc_after_memsetA, called by name. The original header follows. *)
(* A2 (             , lent to Both/), DRAFT edition 1, UNBUILT: the WALK part of the both twin of                   
   under the split by name, RE-WALKED on the both image (dsl_zalloc at        , 82 instructions, both listing
   l.90484-     ). Made from b6's holder          (the ASan walk with the both names). The statement is the holder's
   word for word except one number (the image's length          ->         ) and two heads written whole
   (DslPrimD.dsl_zalloc by rule 14; dsl_zalloc_postA with its Section argument AI: the non-walk part's Section
   units reach this text generalized). What the both function has and the ASan one has not: the cap test on n
   (+ 0x24: here n <= 65536 is a premise, so it is not taken), three UBSan trap checks (V's alignment + 0x30; the
   block's 16-byte alignment + 0xb0; the block's address + 16 not wrapping + 0x114), n + 16 in s2 and the block in
   s1 (ASan: s1 and s2), and a NULL exit that falls into the epilogue. The malloc return is         (A_ZALLOC_RA). *)
(* b6 DRAFT, UNBUILT: both twin of                    (template md5         ); made by                         *)
(* reloc14 57b8d8b5c1078160368ff5d184cb6cbb *)
(*           (ASan family (c), r1           , proved): dsl_zalloc on the set-16 dsl ASan image in the footprint form
   (                     , a heap-calling action:                  ), the twin of               's dsl_zalloc_spec.
   The ASan body (asan/arm/dsl_zalloc-asan.dis,        , 73 insns) checks V+184 / V+176 and the fresh block's first two
   words through the shadow, calls                      (= j __interceptor_trampoline_malloc = AMALLOC_SYM) and
   __asan_memset. The 65536 cap of DSL_BUF_MAX is hoisted into dsl_zalloc's callers on ASan, so n <= 65536 is a
   premise. The malloc call is made with s0 = V + 184: V lies in target_run's fake frame below the stack (the TL's
          option (A)), so the unwinder stops at once and the recorded trace is [AMALLOC_PC; A_ZALLOC_RA] (two al_U
   premises). malloc is AMalloc_iface.AI_malloc through D6A/ImplAKit.implMDA_amalloc; __asan_memset is mmap-port's
   D6A/CalleeF6a.asan_memset_run6aF (a Section hypothesis until its proof is laid); the runtime cells come back after
   malloc by D6A/RtCellsHeapA.rt_cellsA_heap. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShzHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a RtCellsA RtCellsHeapA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA A_flag.   (* shr3_lit, vsh, fix0 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import A_u16.                    (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* b6: the split by name (            's        of       ): the non-walk part of this text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_zallocA.
(* A2: the UBSan layer's image-free kit, for the trap checks' closers (land7_mod8, land15_mod16), named whole *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require USpTac.

(* A2: the three closers below are `Local Ltac` in the non-walk part (Both/DUA/Sp/A_zallocA.v l.209-221), so they do
   not reach this text; they are restated here word for word (Local again). *)
(* a byte outside what __asan_memset changed: the block, its stack window and that window's shadow (StackA.stk_out) *)
(* RETARGET r1 (           ,     speed): keep only the linear-arithmetic hypotheses (<=, <, Z equalities and their /\ \/ ~)
   before (clear_nonarith; Z.div_mod_to_equations) / lia, which otherwise turn every div / mod of the whole memory context into equations. *)
Local Ltac clear_nonarith :=
  repeat match goal with
  | H : ?P |- _ =>
      lazymatch type of P with
      | Prop =>
          lazymatch P with
          | (_ <= _)%Z => fail | (_ < _)%Z => fail | (_ >= _)%Z => fail | (_ > _)%Z => fail | @eq Z _ _ => fail
          | (_ <= _)%nat => fail | (_ < _)%nat => fail | @eq nat _ _ => fail | (_ <= _)%N => fail | (_ < _)%N => fail | @eq N _ _ => fail
          | _ /\ _ => fail | _ \/ _ => fail | ~ _ => fail | (_ <> _) => fail
          | _ => clear H
          end
      end
  end.
(* RETARGET r1 (           ,     speed): lia splits every disjunction and negation of its context (2^j cases), needed or
   not. lia_dj first runs lia without them, then with one of them kept, then as before (so it proves what lia proved);
   zlia = clear_nonarith; Z.div_mod_to_equations; lia_dj. *)
Local Ltac clear_disj :=
  repeat match goal with
  | H : _ \/ _ |- _ => clear H
  | H : ~ _ |- _ => clear H
  end.
Local Ltac clear_disj_but K :=
  repeat match goal with
  | H : _ \/ _ |- _ => tryif constr_eq H K then fail else clear H
  | H : ~ _ |- _ => tryif constr_eq H K then fail else clear H
  end.
Local Ltac lia_dj :=
  first [ (clear_disj; lia)
        | match goal with
          | K : _ \/ _ |- _ => clear_disj_but K; lia
          | K : ~ _ |- _ => clear_disj_but K; lia
          end
        | lia ].
Local Ltac zlia := clear_nonarith; Z.div_mod_to_equations; lia_dj.
(* every disjunction of the context out of sight (of the step tactics' lia) and back *)
Local Definition djh (P : Prop) : Prop := P.
Local Ltac hide_disj := repeat match goal with H : _ \/ _ |- _ => let T := type of H in change (djh T) in H end.
Local Ltac unhide_disj := repeat match goal with H : djh _ |- _ => unfold djh in H end.
(* a disjunction H as one goal per disjunct (a final False closes its goal) *)
Local Ltac split_or H :=
  lazymatch type of H with
  | _ \/ _ => let H2 := fresh "HH" in destruct H as [H|H2]; [| split_or H2]
  | False => destruct H
  | _ => idtac
  end.

Local Ltac notin_fr :=
  let HH := fresh "HH" in
  intros HH;
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in HH;
  unfold shadow_of, nshz, SHB in HH;
  rewrite ?Z2Nat.id in HH by (rewrite ?Z.shiftr_div_pow2 by lia_dj; zlia);
  rewrite ?Z.shiftr_div_pow2 in HH by lia_dj;
  split_or HH; zlia.
(* RETARGET r1 (    speed): the bounds of the divisions of ONE hypothesis / of the goal only (Z.div_mod_to_equations makes
   them for every division of the context) *)
Lemma zdw_div_bounds : forall a b : Z, 0 < b -> 0 <= a - b * (a / b) < b.
Proof. intros a b Hb. pose proof (Z.mod_pos_bound a b Hb) as H1. rewrite Z.mod_eq in H1 by lia. exact H1. Qed.
Local Ltac dm_pose a b :=
  lazymatch goal with
  | _ : 0 <= a - b * (a / b) < b |- _ => fail
  | _ => pose proof (zdw_div_bounds a b ltac:(reflexivity))
  end.
Local Ltac dm_in H := repeat match type of H with context [?a / ?b] => dm_pose a b end.
Local Ltac dm_goal := repeat match goal with |- context [?a / ?b] => dm_pose a b end.
(* notin_frh2 in sentences: notin_pre makes one goal per range memset changed; notin_case K1 K2 closes the first *)
Local Ltac notin_pre :=
  let HH := fresh "HH" in
  intros HH;
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in HH;
  unfold shadow_of, nshz, SHB in HH;
  rewrite ?Z2Nat.id in HH by (rewrite ?Z.shiftr_div_pow2 by lia_dj; clear_nonarith; dm_goal;
                              first [ (clear_disj; lia) | (Z.div_mod_to_equations; lia_dj) ]);
  rewrite ?Z.shiftr_div_pow2 in HH by lia_dj;
  split_or HH.
Local Ltac notin_case K1 K2 :=
  clear_nonarith; match goal with H : _ |- _ => dm_in H end;
  first [ (clear_disj_but K1; lia) | (clear_disj_but K2; lia) | (clear_disj; lia) | (Z.div_mod_to_equations; lia_dj) ].
(* notin_fr with the two placement facts its cases need named first, and only the case's own division bounds *)
Local Ltac notin_frh2 K1 K2 :=
  let HH := fresh "HH" in
  intros HH;
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in HH;
  unfold shadow_of, nshz, SHB in HH;
  rewrite ?Z2Nat.id in HH by (rewrite ?Z.shiftr_div_pow2 by lia_dj; clear_nonarith; dm_goal;
                              first [ (clear_disj; lia) | (Z.div_mod_to_equations; lia_dj) ]);
  rewrite ?Z.shiftr_div_pow2 in HH by lia_dj;
  split_or HH; clear_nonarith; dm_in HH;
  first [ (clear_disj_but K1; lia) | (clear_disj_but K2; lia) | (clear_disj; lia) | (Z.div_mod_to_equations; lia_dj) ].

(* a disjunctive placement fact, out of lia's sight and back *)
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.


#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).
Local Notation FKB c A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) A n).

(* ===================================================================== *)
(** ** The contract                                                       *)
(* ===================================================================== *)
Section ZallocA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  (** mmap-port's __asan_memset in the footprint form (D6A/CalleeF6a d87ed72e, frozen; discharged by
      D6A/AsanCalleeF6a.asan_memset_run6aF_ok) *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Variable RESV : list (Z * Z).

  (* RETARGET r1 (     (4),            ): the Qed split at the __asan_memset return (f_dsl_zalloc + 0xac). From memset's
     post to dsl_zalloc's post; the premises are dsl_zalloc_specA's context at that point (image values by name, ablk /
     amem_rng folded and unfolded again below, the ATOP bounds re-derived). *)
  Lemma dsl_zalloc_after_memsetA : forall
      (RNG : footprint)
      (L : alayout)
      (sp vA n lo : Z)
      (v : vmc)
      (d : DS)
      (s : PStateA)
      (LB : list ablock)
      (m : mem)
      (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (m0 : mem)
      (WF : vmc_wf v)
      (AL : vA mod 8 = 0)
      (LIVE : mv_live v = d_live d)
      (LR : 0 <= mv_live v <= 4194304)
      (NR : 0 <= n <= 65536)
      (HA : AHEAPa L RNG (psa_m s) LB m)
      (cV FA fn : Z)
      (INV : In (FKB cV FA fn) LB)
      (FAV : FA <= vA)
      (VFA : vA + 648 <= FA + fn)
      (VR : amem_rng vA 648)
      (MI : mem_inv psegs m0)
      (LOA : ATOP + 4096 <= lo)
      (LOS : lo <= sp - (64 + 4096))
      (SP16 : sp mod 16 = 0)
      (STOP : sp <= ABase.al_top L)
      (U2 : In [ABase.AMALLOC_PC; A_ZALLOC_RA] (ABase.al_U L))
      (U1 : In [ABase.AMALLOC_PC] (ABase.al_U L))
      (RV : AMalloc_iface.aresv_ok L RESV)
      (RT : RtCellsA.rt_cellsA m)
      (SV : Z)
      (SZS : stk_shz0 psegs m sp (64 + 4096))
      (FSTK : rng RNG lo (ABase.al_top L - lo))
      (FIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo))
      (FV : rng RNG vA 648)
      (FVS : rng RNG SV 81)
      (TOP47 : ABase.al_top L <= 2 ^ 47)
      (FB : AddrAU.img_hi <= FA /\ 0 <= fn /\ FA + fn <= ATOP)
      (R1 : 0 <= mv_live v < 2 ^ 64)
      (R2 : 0 <= mv_arena v < 2 ^ 64)
      (LO0 : 0 <= lo)
      (SPR : 0 <= sp <= 2 ^ 47)
      (SPI : AddrAU.img_hi + 4096 <= sp - 4160)
      (SHB0 : shbase_ok Segs6a.s6a_segs m)
      (N81 : nshz vA 648 = 81%nat)
      (SZV0 : shz0 psegs m vA 648)
      (VB47 : vA + 648 <= 2 ^ 47)
      (SV0 : 0 <= SV)
      (SVS : SV + 81 <= lo)
      (SVV : SV + 81 <= vA \/ vA + 648 <= SV)
      (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81)
      (ESV : id (SV = Z.shiftr vA 3 + SHB))
      (MU : munch [(sp + -64, sp)] m m0)
      (WM : wmono psegs m m0)
      (NOK : (Z.to_N n <= 65536)%N)
      (RFR0 : rng RNG (sp + -64) 64)
      (ST : stk psegs m0 lo (sp + -64))
      (junk : list byte)
      (RD : ov_read_bytes psegs m0 (wa (SV + 23)) 1 = Some [Z_to_bv 8 0])
      (LOK : (Z.to_N (d_live d) + (16 + Z.to_N n) <= 4194304)%N)
      (LOK2 : mv_live v + (16 + n) <= 4194304)
      (p : aptrA)
      (s' : PStateA)
      (RNG' : footprint)
      (SOE : psa_so s' = psa_so s)
      (LE : ITreeAU2.fp_le RNG RNG')
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
      (m2 : mem)
      (MI2 : mem_inv psegs m2)
      (ST2 : stk psegs m2 lo (sp + -64))
      (HPR : AMalloc_iface.aheap_pres CI LB (sp + -64) m0 m2)
      (A : Z)
      (junk2 : list byte)
      (BR : ABase.ablock_range A (16 + n))
      (HA2 : AHEAPa L RNG' (fst (psa_m s', Some p)) (HB p A (16 + n) :: LB) m2)
      (BLK : rw_cells psegs m2 A [CB (Z.to_nat (16 + n)) junk2])
      (RA : rng RNG' A (16 + n))
      (RAS : rng RNG' (AsanEmbed.shad A) (AsanEmbed.shlen (16 + n + 7)))
      (BK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A (A + (16 + n)))
      (BN0 : 0 <= 16 + n)
      (BTOP : A + (16 + n) <= ATOP)
      (BM16 : A mod 16 = 0)
      (A0e : AddrAU.img_hi <= A)
      (ABS : ABase.ablock_shadow m2 A (16 + n))
      (WRB : wr_at psegs m2 A (16 + n))
      (RLO RHI : Z)
      (RL0 : RLO mod 4096 = 0)
      (RH0 : RHI mod 4096 = 0)
      (RLA : RLO + 64 <= A)
      (RHA : A + (16 + n) + 64 <= RHI)
      (RRW : rng RNG' (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO)))
      (WRW : wr_at psegs m2 (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO)))
      (NEV : HB p A (16 + n) <> FKB cV FA fn)
      (DJV : A + (16 + n) <= FA \/ FA + fn <= A)
      (BV : vA + 648 <= A \/ A + (16 + n) <= vA)
      (V2 : VAT psegs m2 vA v)
      (FR2 : rw_cells psegs m2 (sp + -64) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk))))))); C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
      (SZV2 : u8ro psegs m2 SV (repeat (Z_to_bv 8 0) 81))
      (SZW2 : u8ro psegs m2 (shadow_of (sp - 4160)) (repeat (Z_to_bv 8 0) (nshz (sp - 4160) 4096)))
      (MAPA : MemRel.mapped m2 A (16 + n))
      (A8 : A mod 8 = 0)
      (SHZA : shz psegs m2 A (16 + n))
      (AWIN : Callee6a.asan_win m2 A (16 + n))
      (RT2 : RtCellsA.rt_cellsA m2)
      (SZW2' : stk_shz0 psegs m2 (sp + -64) 4096)
      (MAPS : MemRel.mapped m2 (sp + -64 - 4096) 4096)
      (FIMG2 : rng RNG' AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo))
      (FSTK2 : rng RNG' lo (ABase.al_top L - lo))
      (FV2 : rng RNG' vA 648)
      (FVS2 : rng RNG' SV 81)
      (RSW : rng RNG' (sp + -64 - 4096) 4096)
      (WSR : CalleeF6a.win_shad_rng RNG' A (16 + n))
      (ms' : machine_state)
      (POST : CalleeF6a.asan_memsetF_post (Z_to_bv 64 (AddrAU.f_dsl_zalloc + 0xac)) (Z_to_bv 64 (sp + -64)) x3 (Z_to_bv 64 RATP_A) (Z_to_bv 64 (vA + 184)) (Z_to_bv 64 A) (Z_to_bv 64 (n + 16)) (Z_to_bv 64 vA) (Z_to_bv 64 (SV + 23)) (Z_to_bv 64 SHB) x22 x23 x24 x25 x26 x27 F fc m2 A 0 (16 + n) ms'),
      evtF psegs RNG' (fun ms'0 : machine_state => ITreeAU2.fp_le RNG RNG' /\ dsl_zalloc_postA AI x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 L sp vA n v d s LB lo m (true, sd_arena_calls (sd_live (sd_arena d ((p, 16 + n) :: d_arena d)) (d_live d + (16 + n))) (N.succ (d_arena_calls d))) s' RNG' ms'0) ms'.
  Proof.
    intros RNG L sp vA n lo v d s LB m F fc x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m0 WF AL LIVE LR NR HA cV FA fn INV FAV VFA VR MI LOA LOS SP16 STOP U2 U1 RV RT SV SZS FSTK FIMG FV FVS TOP47 FB R1 R2 LO0 SPR SPI SHB0 N81 SZV0 VB47 SV0 SVS SVV HN81 ESV MU WM NOK RFR0 ST junk RD LOK LOK2 p s' RNG' SOE LE t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m2 MI2 ST2 HPR A junk2 BR HA2 BLK RA RAS BK BN0 BTOP BM16 A0e ABS WRB RLO RHI RL0 RH0 RLA RHA RRW WRW NEV DJV BV V2 FR2 SZV2 SZW2 MAPA A8 SHZA AWIN RT2 SZW2' MAPS FIMG2 FSTK2 FV2 FVS2 RSW WSR ms' POST.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    unfold amem_rng, HIGHMEM_LO, SHB in VR.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
      destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS3 & FL & AG & SZ3 & GR & MI3).
      subst ms'.
      change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in SZ3, MI3.
      lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k) by (symmetry; apply ret_pc_even; [lia_dj| reflexivity]) end.
      rewrite unsigned_lit in AG, SZ3 by lia_dj.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in AG, SZ3.
      unfold stk_shz0, shz0 in SZ3. replace (sp + -64 - 4096) with (sp - 4160) in SZ3 by lia_dj.
      (* what memset left alone: V, the frame, V's shadow, the block's shadow *)
      assert (SVB : SV + 81 <= A \/ A + (16 + n) <= SV).
      { unfold id in ESV. rewrite ESV. unfold SHB. rewrite Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8.
        zlia. }
      assert (SVSS : SV + 81 <= (sp - 4160) / 2 ^ 3 + 2147450880).
      { unfold id in ESV. rewrite ESV. unfold SHB. rewrite !Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8.
        zlia. }
      assert (V3 : VAT psegs m3 vA v).
      { unfold VAT in V2 |- *. eapply rw_cells_agree; [exact V2| exact AG|].
        intros x Hx. rewrite vcells_size in Hx. unfold VSIZE in Hx.
        notin_pre. notin_case BV VR. notin_case BV VR. notin_case BV VR. }
      lazymatch type of FR2 with rw_cells _ _ _ ?cs =>
        assert (FR3 : rw_cells psegs m3 (sp + -64) cs)
          by (eapply rw_cells_agree; [exact FR2| exact AG|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx; notin_frh2 BV VR) end.
      assert (SZV3 : u8ro psegs m3 SV (repeat (Z_to_bv 8 0) 81)).
      { unfold u8ro in SZV2 |- *. eapply bytes_at_agree; [exact SZV2| exact AG|]. intros i Hi. rewrite repeat_length in Hi.
        notin_pre. notin_case SVB VR. notin_case SVB VR. notin_case SVB VR. }
      assert (SAZ2 : u8ro psegs m2 (Z.shiftr A 3 + SHB) (repeat (Z_to_bv 8 0) 2)).
      { unfold u8ro, bytes_at.
        split; [unfold SHB; rewrite Z.shiftr_div_pow2 by lia_dj; zlia|].
        split; [cbn [length repeat]; unfold SHB; rewrite Z.shiftr_div_pow2 by lia_dj; zlia|].
        intros i Hi. cbn [length repeat] in Hi. rewrite nth_error_repeat by lia_dj.
        pose proof (ABS (Z.of_nat i) ltac:(lia_dj) ltac:(lia_dj)) as E.
        replace (8 * Z.of_nat i + 8 <=? 16 + n) with true in E by (symmetry; apply Z.leb_le; lia_dj).
        unfold mrd.
        replace (wa (Z.shiftr A 3 + SHB + Z.of_nat i)) with (wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A + Z.of_nat i))
          by (f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB; lia_dj).
        rewrite E. reflexivity. }
      assert (SAZ3 : u8ro psegs m3 (Z.shiftr A 3 + SHB) (repeat (Z_to_bv 8 0) 2)).
      { unfold u8ro in SAZ2 |- *. eapply bytes_at_agree; [exact SAZ2| exact AG|]. intros i Hi. rewrite repeat_length in Hi.
        notin_pre. notin_case BK VR. notin_case BK VR. notin_case BK VR. }
      assert (ST3 : stk psegs m3 lo (sp + -64)).
      { destruct ST2 as (S0 & S1 & S2). split; [exact S0|]. split; [exact S1|]. intros a Ha.
        destruct (S2 a Ha) as (_ & b & Hb). rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia_dj; lia_dj).
        assert (NN : m3 (wa a) <> None) by (apply GR; rewrite Hb; discriminate).
        split.
        - unfold wview. destruct (m3 (wa a)) eqn:E; [discriminate| contradiction].
        - rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia_dj; lia_dj).
          destruct (m3 (wa a)) as [b'|] eqn:E; [eauto| contradiction]. }
      pose proof (wr_at_transport psegs m2 m3 A (16 + n) WRB (wmono_grow psegs m2 m3 GR)) as WRB3.
      pose proof (filled_cells m3 A (16 + n) FL WRB3 ltac:(lia_dj) ltac:(lia_dj) ltac:(lia_dj)) as FLC.
      destruct (zero_block_splitA m3 A n ltac:(lia_dj) FLC) as [BH BP].
      clear V2 FR2 SZV2 SAZ2 ST2 MAPA SHZA AWIN SZW2' MAPS RSW WSR WRB WRB3 FLC FL BLK RT2 MI2 FIMG2.
      pose proof (munch_refl [(A, A + 16); (vA + 176, vA + 192); (sp + -64, sp)] m3) as MU2.
      pose proof (wmono_refl psegs m3) as WM2.
      (* the block's shadow base as an atom, with what the store checks need of it *)
      assert (SAB : Z.shiftr A 3 + SHB + 2 <= A \/ A + (16 + n) <= Z.shiftr A 3 + SHB).
      { unfold SHB. rewrite Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8. zlia. }
      assert (SAV : Z.shiftr A 3 + SHB + 2 <= vA \/ vA + 648 <= Z.shiftr A 3 + SHB).
      { unfold SHB. rewrite Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8. zlia. }
      assert (SAS : Z.shiftr A 3 + SHB + 2 <= SV \/ SV + 81 <= Z.shiftr A 3 + SHB).
      { unfold id in ESV. rewrite ESV. unfold SHB. rewrite !Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8.
        zlia. }
      assert (SAL : 0 <= Z.shiftr A 3 + SHB /\ Z.shiftr A 3 + SHB + 2 <= lo).
      { unfold SHB. rewrite Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8. zlia. }
      (* RETARGET r1 (    speed): SVB and SAB as ONE disjunction (both follow from BK's side), for the store at the block *)
      assert (SVAB : (A + (16 + n) <= SV /\ A + (16 + n) <= Z.shiftr A 3 + SHB) \/ (SV + 81 <= A /\ Z.shiftr A 3 + SHB + 2 <= A)).
      { destruct BK as [[B1 B2]|[B1 B2]]; [left|right]; unfold id in ESV; rewrite ESV; unfold SHB;
          rewrite !Z.shiftr_div_pow2 by lia_dj; change (2 ^ 3) with 8; zlia. }
      assert (RSA : rng RNG' (Z.shiftr A 3 + SHB) 2).
      { eapply rng_sub; [exact RAS| |];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
          rewrite !Z.shiftr_div_pow2 by lia_dj; change (2 ^ 3) with 8; zlia. }
      assert (HN2 : Z.of_nat (length (repeat (Z_to_bv 8 0) 2)) = 2) by (rewrite repeat_length; reflexivity).
      set (SA := Z.shiftr A 3 + SHB) in *. assert (ESA : id (SA = Z.shiftr A 3 + SHB)) by reflexivity. clearbody SA.
      (* memset's own stack shadow window is kept for the post only: hidden from the store tactic *)
      lazymatch type of SZ3 with ?T => change (id T) in SZ3 end.
      lazymatch type of SZW2 with ?T => change (id T) in SZW2 end.
      assert (A0 : AddrAU.img_hi <= A) by (destruct BK as [[B1 _]|[B1 _]]; lia_dj).
      clear VR BK DJV SAS.
      hide BV. hide SVB. hide SAB. hide SVV. hide SVAB. hide SAV.
      vat_open V3.
      (* UBSan check (+ 0xac, + 0xb0): and a0,s1,15 ; bnez a0 -> unimp : the block is 16-aligned (BM16, from
         the allocator model's ablock_range) *)
      zstep. zstep. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.land15_mod16 A) by lia_dj. brF_f K. clear K.
      (* add a0,s3,176 ; srl a1,a0,3 ; add a1,a1,s5 ; lbu shadow(V+176) ; bnez *)
      (zstep; zstep; zstep; vsh vA 176 SV ESV; shz_rd SZV3 22;
      zstep; zstep; if_false).
      (* srl a1,s1,3 ; add a1,a1,s5 ; lbu shadow(A) ; bnez *)
      (zstep; zstep; replace (Z.shiftr A 3 + SHB) with SA by (unfold id in ESA; rewrite ESA; reflexivity);
      shz_rd SAZ3 0; fix0; zstep; zstep; if_false).
      (* ld a2,0(a0) : the old arena ; add a1,s1,8 ; sd a2,0(s1): V, V's shadow and the block's shadow stay *)
      (* RETARGET r1 (    speed): V's shadow and the block's shadow are out of the stores' sight (each store then needs
         BV alone); they are read back below from m3 through the munch MU2 *)
      hide SZV3. hide SAZ3.
      zstep. zstep. (unhide BV; zstep; hide BV).
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        assert (SAZ4 : u8ro psegs mc SA (repeat (Z_to_bv 8 0) 2))
          by (unfold id in SAZ3, SAB, SAV; unfold u8ro in SAZ3 |- *; eapply bytes_at_munch; [exact SAZ3| exact MU2|];
              intros i Hi; rewrite repeat_length in Hi; cbn [outside]; repeat split; try exact I;
              first [ (clear - Hi SAB NR; lia) | (clear - Hi SAV; lia) | (clear - Hi SAL LOS; lia) | lia_dj ]) end.
      (* srl a2,a1,3 ; add a2,a2,s5 ; lbu shadow(A+8) ; bnez: the block's shadow is not read again *)
      (zstep; zstep; shr3_lit A 8; replace (Z.shiftr A 3 + 1 + SHB) with (SA + 1) by (unfold id in ESA; rewrite ESA; ring);
      shz_rd SAZ4 1; zstep; zstep; if_false).
      clear SAZ3 SAZ4 SAB.
      (* sd s2,8(s1) : the size ; sd s1,0(a0) : V's arena := the block *)
      (unhide BV; zstep). (zstep; hide BV).
      (* lbu shadow(V+184) through s4 ; bnez *)
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        assert (SZV4 : u8ro psegs mc SV (repeat (Z_to_bv 8 0) 81))
          by (unfold id in SZV3, SVB, SVV; unfold u8ro in SZV3 |- *; eapply bytes_at_munch; [exact SZV3| exact MU2|];
              intros i Hi; rewrite repeat_length in Hi; cbn [outside]; repeat split; try exact I;
              first [ (clear - Hi SVB NR; lia) | (clear - Hi SVV; lia) | (clear - Hi SVS LOS; lia) | lia_dj ]) end.
      (shz_rd SZV4 23; zstep; zstep; if_false).
      clear SZV4.
      (* ld live ; add ; NEW li a1,-16 ; sd live *)
      (zstep; zstep; zstep; unhide BV; zstep; hide BV).
      (* UBSan check (+ 0x114): bgeu s1,a1 -> unimp : the block's address + 16 does not wrap *)
      zstep. brF_f K. clear K.
      (* add a0,s1,16 ; j the epilogue *)
      zstep. zstep.
      (* 7 loads ; add sp ; ret *)
      (* RETARGET r1 (    speed): the chain split into one sentence per step *)
      assert (RFR : rng RNG' (sp + -64) 64) by (eapply rng_sub; [exact FSTK2| lia_dj| lia_dj]).
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR3 ST3 sp. zstep. zstep.
      unhide BV. unhide SVB. unhide SVV. unfold id in SZ3, SZW2.
      (* the post *)
      apply evtF_done. split; [exact LE|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.dsl_zalloc_postA. do 16 eexists.
      split; [reflexivity|]. split; [exact MI3|]. split; [exact ST3|]. split; [exact SOE|].
      lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA ?mf /\ _ =>
        assert (HA3 : AHEAPa L RNG' (psa_m s') (HB p A (16 + n) :: LB) m3);
        [ refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG' (psa_m s') _ m2 m3
                    (fr_ivs ((A, 16 + n) :: stk_out (sp + -64) 4096)) HA2 (agree_out_munch _ _ _ AG) (wmono_grow psegs _ _ GR) _);
          cbn [fr_ivs stk_out fst snd];
          constructor; [right; left; exists (HB p A (16 + n)); split; [left; reflexivity| cbn; lia_dj]|];
          constructor; [left; left; cbn [fst snd]; lia_dj|];
          constructor; [|constructor];
          right; right; left; cbn [fst snd]; unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
          rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia_dj; change (2 ^ 3) with 8; zlia);
          rewrite !Z.shiftr_div_pow2 by lia_dj; change (2 ^ 3) with 8; zlia
        | assert (HAf : AHEAPa L RNG' (psa_m s') (HB p A (16 + n) :: LB) mf)
            by (refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG' (psa_m s') _ m3 mf
                          [(A, A + 16); (vA + 176, vA + 192); (sp + -64, sp)] HA3 MU2 WM2 _);
                constructor; [right; left; exists (HB p A (16 + n)); split; [left; reflexivity| cbn; lia_dj]|];
                constructor; [left; right; right; exists cV, FA, fn; split; [right; exact INV| cbn [fst snd]; lia_dj]|];
                constructor; [left; left; cbn [fst snd]; lia_dj| constructor]) ] end.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HAf RT)|].
      split; [unfold shz0, VSIZE; rewrite N81; unfold shadow_of; unfold id in ESV; rewrite <- ESV;
              unfold id in SZV3; unfold u8ro in SZV3 |- *; eapply bytes_at_munch; [exact SZV3| exact MU2|];
              intros i Hi; rewrite repeat_length in Hi; cbn [outside]; repeat split; try exact I;
              first [ (clear - Hi SVB NR; lia) | (clear - Hi SVV; lia) | (clear - Hi SVS LOS; lia) | lia_dj ]|].
      split.
      { (* what the caller keeps: four stages, the frame stores, malloc, memset, the stores after memset *)
        intros a Ha HC NV. clear BV SVB SVV.   (* RETARGET r1 (    speed): placement facts this block does not use *)
        pose proof (client_lo AI _ _ _ _ _ _ _ HA HC) as HS.
        assert (HC' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB (sp + -64) a)
          by (destruct HC as [H|H]; [left; lia_dj| right; exact H]).
        destruct (HPR a Ha HC') as [E2 W2].
        assert (NB : ~ (A <= a < A + (16 + n)))
          by (intros HB'; exact (blk_not_client AI _ _ _ _ _ _ _ _ sp a HA2 HB' ltac:(lia_dj) HC)).
        assert (E01 : m0 (wa a) = m (wa a)) by (apply MU; rewrite wa_unsigned by lia_dj; cbn [outside]; split; [lia_dj| exact I]).
        assert (E23 : m3 (wa a) = m2 (wa a)).
        { destruct (Z_lt_le_dec a (shadow_of (sp - 4160))) as [L1|L1];
            [| destruct (Z_lt_le_dec a (shadow_of (sp - 4160) + Z.of_nat (nshz (sp - 4160) 4096))) as [L2|L2]].
          - apply AG. rewrite wa_unsigned by lia_dj. cbn [stk_out OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges].
            replace (sp + -64 - 4096) with (sp - 4160) by lia_dj. intros [HH|[HH|[HH|[]]]]; lia_dj.
          - eapply zero_window_eq; [exact SZW2| exact SZ3| lia_dj| | lia_dj].
            unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8. zlia.
          - apply AG. rewrite wa_unsigned by lia_dj. cbn [stk_out OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges].
            replace (sp + -64 - 4096) with (sp - 4160) by lia_dj. intros [HH|[HH|[HH|[]]]]; lia_dj. }
        lazymatch goal with MUf : munch _ m3 ?mf |- ?mf' (wa a) = m (wa a) /\ _ =>
          assert (E3f : mf (wa a) = m3 (wa a))
            by (apply MUf; rewrite wa_unsigned by lia_dj; cbn [outside]; repeat split; try exact I;
                first [ (clear - NB NR; lia) | (clear - NV; lia) | (clear - HS LOA LOS; lia)
                      | (clear_disj_but NB; lia) | (clear_disj_but NV; lia) | (clear_disj_but HS; lia) | lia_dj ]) end.
        split; [rewrite E3f, E23, E2, E01; reflexivity|].
        intros W0. apply WM2. apply (wmono_grow psegs _ _ GR). apply W2. apply WM. exact W0. }
      exists p, A. split; [reflexivity|]. split; [reflexivity|]. split; [exact BR|]. split; [exact LOK2|]. split; [exact HAf|].
      split.
      { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs _ A
                        [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + n))]
                        [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).
        split; [replace (16 + n) with (n + 16) by lia_dj; exact BH|].
        cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia_dj. exact BP. }
      split; [vat_close; replace (mv_live v + (16 + n)) with (mv_live v + (n + 16)) by lia_dj; exact V3|].
      split; [exact RA| exact RAS].
  Qed.

  Lemma dsl_zalloc_specA : forall (RNG : footprint) (L : alayout) (sp vA n lo : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> vA mod 8 = 0 -> mv_live v = d_live d -> 0 <= mv_live v <= 4194304 ->
    0 <= n <= 65536 ->
    AHEAPa L RNG (psa_m s) LB m -> v_in_fake LB vA -> amem_rng vA VSIZE ->
    mem_inv psegs m -> stk psegs m lo sp -> ATOP + 4096 <= lo -> lo <= sp - ZALLOC_STACK_A -> sp mod 16 = 0 ->
    sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; A_ZALLOC_RA] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m -> shz0 psegs m vA VSIZE -> stk_shz0 psegs m sp ZALLOC_STACK_A ->
    (* the footprint: the stack from the run's floor to its top, the image, V and its shadow *)
    rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N n) d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG'
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.dsl_zalloc_postA AI
              x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 L sp vA n v d s LB lo m r s' RNG' ms')
      (MS (mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 n) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros V WF AL LIVE LR NR HA VF VR MI ST LOA LOS SP16 STOP U2 U1 RV RT SZV SZS FSTK FIMG FV FVS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    destruct VF as (cV & FA & fn & INV & FAV & VFA).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INV) as FB.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FB.
    unfold ZALLOC_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK, VSIZE in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FB.
    pose proof (wf_live v WF) as R1. pose proof (wf_arena v WF) as R2. unfold zu64 in R1, R2.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    (* the store tactic's disjointness checks need sp's bounds stated against sp itself *)
    assert (SPR : 0 <= sp <= 2 ^ 47) by lia_dj.
    assert (SPI : AddrAU.img_hi + 4096 <= sp - 4160) by lia_dj.
    pose proof RT as (SHB0 & _). pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR in GOT, SHV.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
    (* V's 81 shadow bytes, at its aligned base *)
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (zlia). reflexivity. }
    pose proof SZV as SZV0.
    unfold shz0 in SZV. rewrite N81 in SZV. unfold shadow_of in SZV.
    rewrite N81 in FVS. unfold shadow_of in FVS. change (Z.of_nat 81) with 81 in FVS.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in VR; lia_dj).
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia_dj; zlia).
    assert (SVS : Z.shiftr vA 3 + SHB + 81 <= lo).
    { unfold SHB. rewrite Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8. zlia. }
    assert (SVV : Z.shiftr vA 3 + SHB + 81 <= vA \/ vA + 648 <= Z.shiftr vA 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8.
      zlia. }
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* the model's head: getD, then the two caps *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc.
    change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
    change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
    apply implMDA_getD.
    destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
    { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia_dj. cbn in NBIG. lia_dj. }
    apply implMDA_prefix.
    vat_open V. unfold A_DSL_ZALLOC.
    (* add sp,-64 ; 7 saves *)
    (* RETARGET r1 (    speed): the frame's own footprint fact, found first by the step tactic's access check *)
    assert (RFR0 : rng RNG (sp + -64) 64) by (eapply rng_sub; [exact FSTK| lia_dj| lia_dj]).
    zstep. carve_frame 64%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* NEW in the both code (+ 0x20, + 0x24): lui a2,0x10 ; bltu a2,a1 -> return 0 : n <= 65536 (premise NR) *)
    zstep. zstep. brF_f K. clear K.
    (* mv s3,a0 ; UBSan check (+ 0x2c, + 0x30): and a0,a0,7 ; bnez a0 -> unimp : V is 8-aligned (premise AL) *)
    zstep. zstep. zstep. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.land7_mod8 vA) by lia_dj. brF_f K. clear K.
    (* auipc ; ld GOT ; ld s5 = shadow base ; add s0,s3,184 ; srl s4 ; add s4 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    (* lbu shadow(V+184) ; bnez *)
    vsh vA 184 SV ESV. shz_rd SZV 23.
    zstep. zstep. if_false.
    (* ld live ; add s2,a1,16 ; add ; lui 0x400 ; bgeu *)
    zstep. zstep. zstep. zstep. zstep.
    (* the frame stores hit the thread stack, a client range of the heap interface *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      assert (HA1 : AHEAPa L RNG (psa_m s) LB m1)
        by (refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG (psa_m s) LB m m1 [(sp + -64, sp)] HA MU WM _);
            constructor; [|constructor]; cbn [fst snd]; left; left; lia_dj) end.
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK].
    - (* the live cap is exceeded: NULL without calling malloc *)
      assert (LB2 : 4194304 < mv_live v + (16 + n))
        by (apply N2Z.inj_lt in LBIG; rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia_dj; cbn in LBIG; lia_dj).
      brF_f K. clear K.
      apply evtF_done. cbv beta iota. apply implMDA_retD.
      (* li a0,0 (it falls into the epilogue: the both code has no `j` here) ; 7 loads ; add sp ; ret *)
      zstep.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.dsl_zalloc_postA. do 16 eexists.
      split; [reflexivity|]. split; [exact MI|]. split; [exact ST|]. split; [reflexivity|].
      lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA ?mf /\ _ =>
        assert (HAf : AHEAPa L RNG (psa_m s) LB mf)
          by (refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG (psa_m s) LB m mf [(sp + -64, sp)] HA MU WM _);
              constructor; [|constructor]; cbn [fst snd]; left; left; lia_dj) end.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HAf RT)|].
      split; [unfold shz0, VSIZE; rewrite N81; unfold shadow_of; unfold id in ESV; rewrite <- ESV; exact SZV|].
      split.
      { intros a Ha HC _. destruct (client_lo AI _ _ _ _ _ _ _ HA HC) as [HS|HS].
        - split; [apply MU; rewrite wa_unsigned by lia_dj; cbn; split; [lia_dj| exact I]| apply WM].
        - split; [apply MU; rewrite wa_unsigned by lia_dj; cbn; split; [lia_dj| exact I]| apply WM]. }
      split; [exact LB2|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact HAf|]. vat_close. exact V.
    - (* the grant path *)
      assert (LOK2 : mv_live v + (16 + n) <= 4194304)
        by (apply N2Z.inj_le in LOK; rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LOK by lia_dj; cbn in LOK; lia_dj).
      brF_t K. clear K.
      (* mv a0,s2 ; jal                      ; [there] j __interceptor_trampoline_malloc *)
      zstep. zstep. zstep.
      apply evtF_done. cbv beta iota.
      replace (Z.of_N (16 + Z.to_N n)) with (16 + n) by lia_dj.
      clear GOT SHV.
      (* the shadow window of memset's stack, [sp - 4160, sp - 64): zero at entry, untouched by the frame stores *)
      lazymatch goal with |- implMDA _ _ _ _ (MS _ _ _ _ _ ?m1 _) =>
        assert (SZW1 : shz0 psegs m1 (sp - 4160) 4096)
          by (unfold stk_shz0 in SZS;
              pose proof (shz0_sub psegs m (sp - (64 + 4096)) (64 + 4096) (sp - 4160) 4096 ltac:(lia_dj) ltac:(lia_dj) ltac:(lia_dj) ltac:(lia_dj) ltac:(lia_dj) SZS) as W0;
              unfold shz0, u8ro in W0 |- *; eapply bytes_at_munch; [exact W0| exact MU|];
              intros i Hi; rewrite repeat_length in Hi; cbn [outside]; split; [|exact I];
              unfold shadow_of, SHB, nshz in *; rewrite !Z.shiftr_div_pow2 in * by lia_dj;
              change (2 ^ 3) with 8 in *; zlia) end.
      (* malloc(16 + n), through the heap interface *)
      lazymatch goal with |- implMDA _ _ _ _ (MS _ _ _ _ _ ?m1 _) =>
        eapply (implMDA_liftP_bind RNG (amallocD RESV (16 + n)) _ d s
                  (fun (r : option aptrA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
                     match r with
                     | Some p => psa_so s' = psa_so s
                         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.amalloc_post CI AHEAPa L RNG
                              (Z_to_bv 64 A_ZALLOC_RA) (Z_to_bv 64 (sp + -64)) x3 (Z_to_bv 64 RATP_A)
                              (Z_to_bv 64 (vA + 184)) x9 (Z_to_bv 64 (n + 16)) (Z_to_bv 64 vA) (Z_to_bv 64 (SV + 23))
                              (Z_to_bv 64 SHB) x22 x23 x24 x25 x26 x27 F fc (psa_m s) LB (16 + n) lo m1 (psa_m s', Some p) RNG' ms'
                     | None => False
                     end)) end.
      { apply implMDA_amalloc.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF_epost_mono.
        - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_malloc AI L RNG
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (psa_m s) LB (16 + n) lo [] RESV);
            rewrite ?unsigned_lit by (unfold A_ZALLOC_RA; lia_dj);
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AREQMAX, A_ZALLOC_RA,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC.
          all: first [ exact HA1 | exact MI | exact ST | exact RV | reflexivity | (f_equal; lia_dj)
                     | (apply aunw_low; rewrite ?unsigned_lit by lia_dj; [lia_dj| lia_dj| exact U2| exact U1| exact FSTK])
                     | (eapply rng_sub; [exact FSTK| lia_dj| lia_dj])
                     | (zlia) | lia_dj ].
        - intros [st' r] RNG' ms' PO. destruct r as [p|]; [|exact I]. cbn [fst snd]. split; [reflexivity| exact PO]. }
      (* after malloc: the new block A of 16 + n bytes *)
      intros r s' RNG' ms' HQ1. destruct r as [p|]; [|contradiction].
      destruct HQ1 as (SOE & LE & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2
                       & EMS & MI2 & ST2 & HPR & RR).
      subst ms'. cbn [snd] in RR. destruct RR as (A & junk2 & EA & BR & HA2 & BLK & RA & RAS & _). subst a0'.
      cbv beta iota. apply implMDA_modify_ret.
      change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs with psegs in MI2, ST2, BLK.
      replace (ret_pc (Z_to_bv 64 A_ZALLOC_RA)) with (Z_to_bv 64 A_ZALLOC_RA)
        by (symmetry; apply ret_pc_even; [unfold A_ZALLOC_RA; lia_dj| reflexivity]).
      unfold A_ZALLOC_RA.
      rewrite unsigned_lit in HPR, ST2 by lia_dj.
      pose proof BR as (BK & BN0 & BTOP & BM16).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
      (* RETARGET r1 (    speed): the block's floor without BK's disjunction *)
      assert (A0e : AddrAU.img_hi <= A) by (destruct BK as [[B1 _]|[B1 _]]; lia_dj).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA2 (or_introl eq_refl))
        as (_ & _ & _ & _ & ABS & WRB & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & WRW)).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs with psegs in WRB, WRW.
      assert (NEV : HB p A (16 + n) <> FKB cV FA fn) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA2
                    (or_introl eq_refl) (or_intror INV) NEV) as DJV.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJV.
      assert (BV : vA + 648 <= A \/ A + (16 + n) <= vA) by lia_dj.
      unfold amem_rng, HIGHMEM_LO, SHB in VR.
      (* what malloc kept: every client address at its sp *)
      assert (KP : forall x, 0 <= x < 2^64 ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB (sp + -64) x ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m0 m2 x)
        by (intros x Hx HC; destruct (HPR x Hx HC) as [E W]; apply rd_keep_eq; [exact E| exact W]).
      assert (V0 : VAT psegs m0 vA v) by (vat_close; exact V). clear V.
      assert (V2 : VAT psegs m2 vA v).
      { unfold VAT in V0 |- *. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep psegs m0 m2 vA _ V0).
        intros x Hx. rewrite vcells_size in Hx. unfold VSIZE in Hx. apply KP; [lia_dj|].
        right; right; left. exists (FKB cV FA fn). split; [exact INV| cbn; lia_dj]. }
      lazymatch type of FR with rw_cells _ _ _ ?cs =>
        assert (FR2 : rw_cells psegs m2 (sp + -64) cs)
          by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep psegs m0 m2 _ cs FR);
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia_dj| left; lia_dj]) end.
      clear FR.
      assert (SZV2 : u8ro psegs m2 SV (repeat (Z_to_bv 8 0) 81)).
      { unfold u8ro in SZV |- *. apply (bytes_at_keep m0 m2 SV _ SZV). intros i Hi. rewrite repeat_length in Hi.
        refine (proj1 (KP (SV + Z.of_nat i) ltac:(lia_dj) _)).
        right; right; right. exists (8 * (SV + Z.of_nat i - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
        split; [| symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.shad_unshad].
        right; right. exists cV, FA, fn. split; [exact INV|].
        unfold id in ESV. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. rewrite ESV. unfold SHB.
        rewrite Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8. zlia. }
      clear SZV.
      assert (SZW2 : u8ro psegs m2 (shadow_of (sp - 4160)) (repeat (Z_to_bv 8 0) (nshz (sp - 4160) 4096))).
      { unfold shz0, u8ro in SZW1 |- *. apply (bytes_at_keep m0 m2 _ _ SZW1). intros i Hi. rewrite repeat_length in Hi.
        refine (proj1 (KP (shadow_of (sp - 4160) + Z.of_nat i) _ _)).
        - unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia_dj. change (2 ^ 3) with 8 in *.
          zlia.
        - right; right; right. exists (8 * (shadow_of (sp - 4160) + Z.of_nat i - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
          split; [| symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.shad_unshad].
          left. unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in *.
          rewrite !Z.shiftr_div_pow2 in * by lia_dj. change (2 ^ 3) with 8 in *.
          zlia. }
      clear SZW1 KP V0 HA1.
      (* beqz a0 (A > 0) ; mv s1,a0 ; li a1,0 ; mv a2,s2 ; jal __asan_memset *)
      hide_disj. zstep. brF_f K. clear K. zstep. zstep. zstep. zstep. unhide_disj.
      (* __asan_memset(A, 0, 16 + n): mmap-port's footprint contract *)
      pose proof (cells_mapped m2 A _ BLK ltac:(lia_dj)) as MAPA.
      cbn [cells_size csize] in MAPA. rewrite Nat.add_0_r, Z2Nat.id in MAPA by lia_dj.
      assert (A8 : A mod 8 = 0) by (zlia).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShzHeapA.shz_of_ablock_any psegs m2 A (16 + n) A (16 + n) ABS
                    ltac:(lia_dj) ltac:(lia_dj) A8 ltac:(lia_dj) ltac:(lia_dj) ltac:(lia_dj)) as SHZA.
      assert (AWIN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m2 A (16 + n)).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB, HIGHMEM_LO; destruct BK as [[B1 B2]|[B1 B2]]; [left|right]; lia_dj|].
        split; [lia_dj|]. exists RLO, RHI. split; [zlia|]. split; [zlia|].
        split; [lia_dj|]. split; [lia_dj|]. unfold shw. change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
        replace (shadow_of RLO) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad RLO)
          by (unfold shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB; lia_dj).
        replace (Z.of_nat (nshz RLO (RHI - RLO))) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (RHI - RLO)); [exact WRW|].
        unfold nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen. rewrite !Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (zlia). zlia. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA2 RT) as RT2.
      assert (SZW2' : stk_shz0 psegs m2 (sp + -64) 4096)
        by (unfold stk_shz0, shz0; replace (sp + -64 - 4096) with (sp - 4160) by lia_dj; exact SZW2).
      pose proof (stk_mapped m2 lo (sp + -64) (sp + -64 - 4096) 4096 ST2 ltac:(lia_dj) ltac:(lia_dj) ltac:(lia_dj)) as MAPS.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FIMG) as FIMG2.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FSTK) as FSTK2.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FV) as FV2.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FVS) as FVS2.
      assert (RSW : rng RNG' (sp + -64 - 4096) 4096) by (eapply rng_sub; [exact FSTK2| lia_dj| lia_dj]).
      pose proof (win_shad_rng_blk AI _ _ _ _ _ p A (16 + n) A (16 + n) HA2 (or_introl eq_refl) ltac:(lia_dj) ltac:(lia_dj) ltac:(lia_dj)) as WSR.
      (* RETARGET r1 (    speed): no memset premise needs a placement disjunction: out of lia's sight until the post *)
      hide_disj.
      eapply evtF_cut.
      { eapply (MSETF RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m2 A 0 (16 + n));
          rewrite ?unsigned_lit by lia_dj;
          change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
        all: first [ assumption | reflexivity | (f_equal; lia) | (intros _; split; assumption) | (intros _; assumption)
                   | (unfold HIGHMEM_LO; lia) | lia ]. }
      intros ms' POST. unhide_disj.
      exact (dsl_zalloc_after_memsetA RNG L sp vA n lo v d s LB m F fc x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m0 WF AL LIVE LR NR HA cV FA fn INV FAV VFA VR MI LOA LOS SP16 STOP U2 U1 RV RT SV SZS FSTK FIMG FV FVS TOP47 FB R1 R2 LO0 SPR SPI SHB0 N81 SZV0 VB47 SV0 SVS SVV HN81 ESV MU WM NOK RFR0 ST junk RD LOK LOK2 p s' RNG' SOE LE t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m2 MI2 ST2 HPR A junk2 BR HA2 BLK RA RAS BK BN0 BTOP BM16 A0e ABS WRB RLO RHI RL0 RH0 RLA RHA RRW WRW NEV DJV BV V2 FR2 SZV2 SZW2 MAPA A8 SHZA AWIN RT2 SZW2' MAPS FIMG2 FSTK2 FV2 FVS2 RSW WSR ms' POST).
  Qed.
End ZallocA.
