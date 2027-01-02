(*                      (claim            ,                C2): r2 port of         D17b/DUA/Sp/A_stgHA.v (replay 0),
   names kept; relabel_a1 + repath_a1 (          ), then                     (A_u16 from its r2 twin             ;
   two zstep runs split for     ). *)
(* reloc14 4e7c0e9f7e09d96e54a1ec249a6c19b9 *)
(*         (ASan stage site,           ): stage_bytes(V, D, cap, kind) on the dsl ASan image ([a1115], frame 48),
   its head: the prologue (ra / s0 .. s3 saved; s0 = cap, s1 = D, s2 = V; s3 = the shadow base, through
   __asan_shadow_memory_dynamic_address's GOT slot), then the inlined dsl_choice(3) behind V's shadow checks
   (A_tr_RS1A.tr_R1A's pattern; the partial-granule check out of line at [a1115]), then the three-way dispatch:
   pick 1 -> [a1115] (dsl_take), pick 2 -> [a1115] (dsl_u16, the filler), pick 0 or an exhausted frame -> [a1115]
   (dsl_hget). The paths and the epilogue are A_stgPA. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes.
Import -(notations) DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_u16.   (* image-free models: u8 / u16 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import A_u16.
(*        EDITION s4-d2 (          ; a trial build in tp4;        's text: NOT THE ROW OWNER's EDITION; UNREAD): the
   Require of A_tr_IA is OUT (that text is arm 0's walk of dsl_step: it does not stand at the original image).
   the four names `checkNA`, `checkNA_sound`, `i1_vA`, `set_pc_idIA` TO BE RE-POINTED TO ASegKitA at its next edition
   (they stand below verbatim until then; way (B), the     's word after       ; no proof line changes). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(**        s4-d2: VERBATIM from the patched Both/DUA/Sp/A_tr_IA.v l.45-58 (image-free; U_u8 by its Orig path):
    brute-force check of a byte identity (U_tr_I's); the cursor after one byte; set_pc at the pc is the identity *)
Fixpoint checkNA (k : nat) (f : Z -> bool) : bool := match k with O => true | S k' => f (Z.of_nat k') && checkNA k' f end.
Lemma checkNA_sound : forall k f, checkNA k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [lia|]. cbn [checkNA] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|]. apply (IH f H2). lia.
Qed.

Definition i1_vA (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.vmc) : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.vmc := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_pc v (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_pc v).

Lemma set_pc_idIA : forall v, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_pc v (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.mv_pc v) = v.
Proof. intros []. reflexivity. Qed.

(** clang's `byte % 3` as the stepper renders it: s6 = wz (u8_val v P mod 3), checked over all 256 byte values
    (A_tr_RS1A.mod3_fix, restated: r1 keeps the arm 15 walk files out of the stage site's closure) *)
Local Ltac mod3_fix b EU ZB :=
  lazymatch goal with |- context [wz (Z.land ?ee 255)] =>
    let ee' := eval pattern (bv_unsigned b) in ee in
    lazymatch ee' with ?f _ =>
      let EQ := fresh "EQ" in
      assert (EQ : forall x, 0 <= x < 256 -> Z.land (f x) 255 = x mod 3)
        by (intros x Hx; apply Z.eqb_eq; apply (checkNA_sound 256 (fun x => Z.land (f x) 255 =? x mod 3));
            [vm_compute; reflexivity| exact Hx]);
      let BR := fresh "BR" in
      pose proof (bv_unsigned_in_range 8 b) as BR; unfold bv_modulus in BR;
      replace (Z.land ee 255) with (bv_unsigned b mod 3) by (symmetry; apply (EQ (bv_unsigned b)); lia);
      clear EQ BR
    end
  end;
  rewrite <- ZB, <- EU.

Definition A_STG : Z := AddrA.f_stage_bytes.                          (** [a1115] *)
Definition A_STG_HGET : Z := (addr! (AddrA.f_stage_bytes + 0xc8)).   (** [a1115]: pick 0 (or exhausted): dsl_hget *)
Definition A_STG_FILL : Z := (addr! (AddrA.f_stage_bytes + 0xfc)).   (** [a1115]: pick 2: dsl_u16, the filler *)
Definition A_STG_TAKE : Z := (addr! (AddrA.f_stage_bytes + 0x19c)).  (** [a1115]: pick 1: dsl_take *)

Section HeadA.
  Context {rc : runConstT}.

  (* a branch on two literal words: compute its bv_eqb, then reduce the if *)
  Local Ltac brlit :=
    repeat match goal with |- context [if ?c then _ else _] =>
      lazymatch c with true => fail | false => fail | _ => idtac end;
      let c' := eval vm_compute in c in
      lazymatch c' with true => idtac | false => idtac end;
      change c with c' end;
    cbn beta iota.

  Lemma stg_headA : forall (Q : machine_state -> Prop) (RNG : footprint) (sp vA lo D cap kind : Z) (v : vmc)
      (P : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P ->
    stk psegs m lo sp -> lo + 48 <= sp -> ATOP <= lo ->
    (sp <= vA \/ vA + VSIZE <= sp - 48) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    shbase_ok psegs m -> shz0 psegs m vA VSIZE -> shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrA.img_hi <= vA ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG lo (sp - lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0 <= D < 2^64 -> 0 <= cap < 2^64 -> 0 <= kind < 2^64 ->
    (forall (pick : Z) (pc' : Z) (m' : mem) (junk : list byte) (y1 y10 y11 y12 y14 y15 : word),
       pick = u8_val v P mod 3 ->
       pc' = (if pick =? 1 then A_STG_TAKE else if pick =? 2 then A_STG_FILL else A_STG_HGET) ->
       VAT psegs m' vA (i1_vA v) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' -> stk psegs m' lo (sp - 48) ->
       rw_cells psegs m' (sp - 48) [CB 8 junk; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       shbase_ok psegs m' -> shz0 psegs m' vA VSIZE -> shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24); (sp - 48, sp)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz (sp - 48)) x3 x4 x5 x6 x7 (wz cap) (wz D) y10 y11 y12 (wz kind) y14 y15 x16 x17
                                 (wz vA) (wz SHB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz pc') fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz D) (wz cap) (wz kind) x14 x15 x16 x17 x18 x19
                              x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_STG) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros V PB MI PRE ST LO LOA SEPV SEPP PLP SHB0 SZV SZP RV RP VIM FIMG FST FV FVS FP FPS DR CR KR K.
    unfold A_STG, A_STG_TAKE, A_STG_FILL, A_STG_HGET in *.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl.
    pose proof (wf_prog v WF) as Rpg. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof SHB0 as [GOT SHV]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.A_u16.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.A_u16.A_SHVAR in GOT, SHV.
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    pose proof SZV as SZV1'. unfold shz0, VSIZE in SZV1'. rewrite N81 in SZV1'. unfold shadow_of in SZV1'.
    rewrite N81 in FVS. unfold shadow_of in FVS, FPS. change (Z.of_nat 81) with 81 in FVS.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr vA 3 + SHB + 81 <= sp - 48).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (PB47 : mv_prog v + mv_prog_len v <= 2 ^ 47) by (unfold amem_rng, SHB in RP; lia).
    destruct SZP as (r & LAST & SZU). unfold shadow_of in SZU.
    assert (NBv : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))
                  = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1).
    { unfold shz_bytes, nshz. rewrite length_app, repeat_length. cbn [length].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (HNS : Z.of_nat (nshz (mv_prog v) (mv_prog_len v)) = Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))).
    { rewrite NBv. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id; [reflexivity|]. Z.div_mod_to_equations. lia. }
    rewrite HNS in FPS. clear HNS.
    assert (SP0 : 0 <= Z.shiftr (mv_prog v) 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SP1 : Z.shiftr (mv_prog v) 3 + SHB + Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) <= sp - 48).
    { rewrite NBv. unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SVR : (Z.shiftr vA 3 + SHB + 81 <= vA
                   /\ Z.shiftr (mv_prog v) 3 + SHB + Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) <= vA)
                  \/ (vA + 648 <= Z.shiftr vA 3 + SHB /\ vA + 648 <= Z.shiftr (mv_prog v) 3 + SHB)).
    { rewrite NBv. unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (NB := Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))) in *.
    assert (HNB : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) = NB) by reflexivity.
    clearbody NB. assert (NBR : id (NB = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)) by exact NBv. clear NBv.
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    set (SPB := Z.shiftr (mv_prog v) 3 + SHB) in *; assert (EPB : id (SPB = Z.shiftr (mv_prog v) 3 + SHB)) by reflexivity;
      clearbody SPB.
    pose proof (munch_refl [(vA + 16, vA + 24); (sp - 48, sp)] m) as MU0. pose proof (wmono_refl psegs m) as WM0.
    (* the GOT slot and the shadow-base cell: hidden from the stores, carried by MU0 *)
    let T1 := type of GOT in let T2 := type of SHV in
    assert (GOTh : id T1) by exact GOT; assert (SHVh : id T2) by exact SHV.
    clear GOT SHV SHB0.
    vat_open V.
    (* the prologue: addi sp,-48 ; sd ra,40 ; sd s0,32 ; sd s1,24 ; sd s2,16 ; sd s3,8 *)
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep.
    (* mv s0,a2 ; auipc a2 *)
    zstep. zstep.
    lazymatch goal with M : munch _ m ?mf |- _ =>
      pose proof GOTh as GOT; pose proof SHVh as SHV; unfold id in GOT, SHV;
      (eapply rw_cells_munch in GOT; [| exact M | intros x Hx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR in Hx; cbn in Hx; cbn [outside]; repeat split; try exact I; clear - Hx VIM LO LOA ALO; lia]);
      (eapply rw_cells_munch in SHV; [| exact M | intros x Hx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR in Hx; cbn in Hx; cbn [outside]; repeat split; try exact I; clear - Hx VIM LO LOA ALO; lia])
    end.
    (* ld a2 (GOT) ; ld s3 (the shadow base) ; mv s2,a0 *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR in GOT, SHV. zstep. zstep. zstep. clear GOT SHV.
    (* addi a0,a0,16 ; srl a2 ; add a2,a2,s3 ; lbu a4 = shadow(V+16) ; bnez (not taken) *)
    zstep. zstep. zstep. vsh vA 16 SV ESV. shz_rd SZV1' 2. zstep. zstep. if_false.
    (* mv s1,a1 ; addi a1,s2,32 ; srl ; add ; lbu shadow(V+32) ; bnez (not taken) *)
    zstep. zstep. zstep. zstep. vsh vA 32 SV ESV. shz_rd SZV1' 4. zstep. zstep. if_false.
    (* ld a4 = frame_end ; ld a1 = pc ; bgeu pc,frame_end *)
    zstep. zstep. zstep.
    (* the facts every exit hands back *)
    assert (SBK : forall mf, munch [(vA + 16, vA + 24); (sp - 48, sp)] m mf -> shbase_ok psegs mf).
    { intros mf M. unfold id in GOTh, SHVh. unfold shbase_ok.
      split; (eapply rw_cells_munch; [eassumption| exact M|]);
        intros x Hx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR in Hx; cbn in Hx; cbn [outside]; repeat split;
        try exact I; clear - Hx VIM LO LOA ALO; lia. }
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - (* a byte is left in the frame *)
      brF_f K2. clear K2.
      assert (EPC1 : i1_vA v = set_pc v (mv_pc v + 1)).
      { unfold i1_vA, u8_pc. replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia).
        reflexivity. }
      (* srl a4,s2,3 ; add ; lbu shadow(V) ; bnez (not taken) *)
      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
      shz_rd SZV1' 0. fix0. zstep. zstep. if_false.
      (* lbu a2,0(a2) = shadow(V+16) again ; bnez (not taken) *)
      zstep. zstep. if_false.
      (* ld prog ; addi a4,a1,1 ; sd a4,0(a0) (pc := pc + 1) ; add a0,a2,a1 ; srl a1 ; add a1 *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        assert (SZPc : shz psegs mc (mv_prog v) (mv_prog_len v))
          by (exists r; split; [exact LAST| unfold id in EPB; unfold shadow_of; rewrite <- EPB; exact SZU]) end.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        destruct (shz_read psegs mc (mv_prog v) (mv_prog_len v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia) ltac:(lia)
                    SZPc ltac:(lia)) as (ks & RDP & AOK) end.
      unfold shadow_of in RDP. clear SZPc.
      set (QS := Z.shiftr (mv_prog v + mv_pc v) 3 + SHB) in *.
      lazymatch type of RDP with mrd ?s ?mm (wa QS) = _ =>
        assert (RDQ : ov_read_bytes s mm (wa QS) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
      assert (QSin : SPB <= QS /\ QS + 1 <= SPB + NB).
      { unfold QS. unfold id in EPB, NBR. rewrite EPB, NBR. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        assert (mv_prog v / 8 <= (mv_prog v + mv_pc v) / 8) by (apply Z.div_le_mono; lia).
        assert ((mv_prog v + mv_pc v) / 8 <= (mv_prog v + mv_prog_len v - 1) / 8) by (apply Z.div_le_mono; lia).
        lia. }
      (* lb shadow(prog+pc) *)
      zstep.
      assert (EU : u8_val v P = zbyte_at P (mv_pc v))
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + (* a whole granule: shadow byte 0, bnez not taken *)
        subst ks. zstep. if_false.
        (* lbu a0,0(a0) ; li a1,171 ; mul ; srl 9 ; sll a2,a1,1 ; subw ; subw ; zext.b a0 *)
        zstep.
        zstep.
        zstep.
        zstep.
        zstep.
        zstep.
        zstep.
        zstep.
        mod3_fix b EU ZB.
        (* li a1,1 ; beq a0,a1 -> take | bnez a0 -> fill | hget: the branches stepped on a symbolic pick (A_tr_RSA.tr_RcA) *)
        pose proof (Z.mod_pos_bound (u8_val v P) 3 ltac:(lia)) as M3.
        rewrite EPC1 in K.
        replace (sp + -48) with (sp - 48) in * by lia.
        remember (u8_val v P mod 3) as pk eqn:Epk.
        zstep. zstep.
        destruct (Z.eq_dec pk 1) as [->|N1].
        * first [brF_t Bx; try clear Bx | if_true].
          lazymatch goal with M : munch _ m ?mf, W : wmono _ m ?mf, MIf : mem_inv _ ?mf, STf : stk _ ?mf _ _,
                              FRf : rw_cells _ ?mf (sp - 48) _ |- _ =>
            eapply (K 1); [first [exact Epk | reflexivity] | vm_compute; reflexivity | | exact PB | exact MIf
                          | exact STf | exact FRf | exact (SBK mf M) | | | exact M | exact W] end;
          first [ (vat_close; exact V)
                | (unfold shz0, VSIZE; rewrite N81; unfold shadow_of; unfold id in ESV; rewrite <- ESV; exact SZV1')
                | (exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]) ].
        * first [brF_f Bx; try clear Bx | if_false]. zstep.
          destruct (Z.eq_dec pk 0) as [->|N0].
          -- first [brF_f By; try clear By | if_false].
             lazymatch goal with M : munch _ m ?mf, W : wmono _ m ?mf, MIf : mem_inv _ ?mf, STf : stk _ ?mf _ _,
                                 FRf : rw_cells _ ?mf (sp - 48) _ |- _ =>
               eapply (K 0); [first [exact Epk | reflexivity] | vm_compute; reflexivity | | exact PB | exact MIf
                             | exact STf | exact FRf | exact (SBK mf M) | | | exact M | exact W] end;
             first [ (vat_close; exact V)
                   | (unfold shz0, VSIZE; rewrite N81; unfold shadow_of; unfold id in ESV; rewrite <- ESV; exact SZV1')
                   | (exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]) ].
          -- assert (P2 : pk = 2) by lia. rewrite P2 in *.
             first [brF_t By; try clear By | if_true].
             lazymatch goal with M : munch _ m ?mf, W : wmono _ m ?mf, MIf : mem_inv _ ?mf, STf : stk _ ?mf _ _,
                                 FRf : rw_cells _ ?mf (sp - 48) _ |- _ =>
               eapply (K 2); [first [exact Epk | reflexivity] | vm_compute; reflexivity | | exact PB | exact MIf
                             | exact STf | exact FRf | exact (SBK mf M) | | | exact M | exact W] end;
             first [ (vat_close; exact V)
                   | (unfold shz0, VSIZE; rewrite N81; unfold shadow_of; unfold id in ESV; rewrite <- ESV; exact SZV1')
                   | (exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]) ].
      + (* the last, partial granule: bnez taken to [a1115], (x & 7) < k: blt back to [a1115] *)
        assert (KR' : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
        zstep. brF_t K3. clear K3.
        zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        zstep.
        zstep.
        zstep.
        zstep.
        zstep.
        zstep.
        zstep.
        zstep.
        mod3_fix b EU ZB.
        (* li a1,1 ; beq a0,a1 -> take | bnez a0 -> fill | hget: the branches stepped on a symbolic pick (A_tr_RSA.tr_RcA) *)
        pose proof (Z.mod_pos_bound (u8_val v P) 3 ltac:(lia)) as M3.
        rewrite EPC1 in K.
        replace (sp + -48) with (sp - 48) in * by lia.
        remember (u8_val v P mod 3) as pk eqn:Epk.
        zstep. zstep.
        destruct (Z.eq_dec pk 1) as [->|N1].
        * first [brF_t Bx; try clear Bx | if_true].
          lazymatch goal with M : munch _ m ?mf, W : wmono _ m ?mf, MIf : mem_inv _ ?mf, STf : stk _ ?mf _ _,
                              FRf : rw_cells _ ?mf (sp - 48) _ |- _ =>
            eapply (K 1); [first [exact Epk | reflexivity] | vm_compute; reflexivity | | exact PB | exact MIf
                          | exact STf | exact FRf | exact (SBK mf M) | | | exact M | exact W] end;
          first [ (vat_close; exact V)
                | (unfold shz0, VSIZE; rewrite N81; unfold shadow_of; unfold id in ESV; rewrite <- ESV; exact SZV1')
                | (exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]) ].
        * first [brF_f Bx; try clear Bx | if_false]. zstep.
          destruct (Z.eq_dec pk 0) as [->|N0].
          -- first [brF_f By; try clear By | if_false].
             lazymatch goal with M : munch _ m ?mf, W : wmono _ m ?mf, MIf : mem_inv _ ?mf, STf : stk _ ?mf _ _,
                                 FRf : rw_cells _ ?mf (sp - 48) _ |- _ =>
               eapply (K 0); [first [exact Epk | reflexivity] | vm_compute; reflexivity | | exact PB | exact MIf
                             | exact STf | exact FRf | exact (SBK mf M) | | | exact M | exact W] end;
             first [ (vat_close; exact V)
                   | (unfold shz0, VSIZE; rewrite N81; unfold shadow_of; unfold id in ESV; rewrite <- ESV; exact SZV1')
                   | (exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]) ].
          -- assert (P2 : pk = 2) by lia. rewrite P2 in *.
             first [brF_t By; try clear By | if_true].
             lazymatch goal with M : munch _ m ?mf, W : wmono _ m ?mf, MIf : mem_inv _ ?mf, STf : stk _ ?mf _ _,
                                 FRf : rw_cells _ ?mf (sp - 48) _ |- _ =>
               eapply (K 2); [first [exact Epk | reflexivity] | vm_compute; reflexivity | | exact PB | exact MIf
                             | exact STf | exact FRf | exact (SBK mf M) | | | exact M | exact W] end;
             first [ (vat_close; exact V)
                   | (unfold shz0, VSIZE; rewrite N81; unfold shadow_of; unfold id in ESV; rewrite <- ESV; exact SZV1')
                   | (exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]) ].
    - (* the frame is exhausted: bgeu taken to [a1115]: pick 0 *)
      brF_t K2. clear K2.
      assert (EU : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EPC : i1_vA v = v).
      { unfold i1_vA, u8_pc. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
        apply set_pc_idIA. }
      rewrite EPC in K.
      replace (sp + -48) with (sp - 48) in * by lia.
      lazymatch goal with M : munch _ m ?mf, W : wmono _ m ?mf, MIf : mem_inv _ ?mf, STf : stk _ ?mf _ _,
                          FRf : rw_cells _ ?mf (sp - 48) _ |- _ =>
        eapply (K 0); [rewrite EU; reflexivity | vm_compute; reflexivity | | exact PB | exact MIf | exact STf
                      | exact FRf | exact (SBK mf M) | | | exact M | exact W] end.
      + vat_close. exact V.
      + unfold shz0, VSIZE. rewrite N81. unfold shadow_of. unfold id in ESV. rewrite <- ESV. exact SZV1'.
      + exists r. split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU].
  Qed.
End HeadA.
