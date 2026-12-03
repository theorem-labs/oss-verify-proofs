(*                          (                    , scope r2 = SER-ZS (3);              the dsl_serialize cut   'd        /
          (                                    ), the shared state shape A_serKkitA agreed       ): D17b/DUAU/Tr2/Sp/A_serZsA.v,
   the ZS pieces of AU dsl_serialize (listing                                                  , offsets only):
     ZS_I  f_dsl_serialize + 0x15c .. + 0x270, out at + 0x274 (K_INF, tag 73, the tag local at F0 + 32, shadow byte 4);
     ZS_D  f_dsl_serialize + 0x324 .. + 0x438, out at + 0x43c (K_DEF, tag 68, the tag local at F0 + 48, shadow byte 6).
   Each: the tag byte through dsl_ser_bytes, n, total_in / total_out / adler (two u32 words each), data_type (i64 of an int),
   msg (dsl_ser_str), every z_stream field load behind its shadow check. REPORT (+ 0x620 .. + 0x660) is not reached: the
   pre has a non-null, 8-aligned z_stream with zero shadow at every field read (            's kobjA).
   Written on             's kit A_serKkitA (kgeoA / kinvA / kobjA / kstrA and the 11-15 K-walk Ltacs), after the 11-15
   Both A_serKiAW.ki_headA (its tag .. msg part) on the AU listing (AU order: the tag first, then the null / alignment tests).
   The post's stream: zs_hd_outA (the field VALUES); zs_hd_out_zhead gives ZSerPub.ser_zhead from the zstrm record.
   Statements:        (                  ); n's bound 0 <= n < 2^64 as 11-15 ki_headA (ser_u32 = le_bytes 4: the low word).
   Built on A_serKkitA r2 08b3303e (kownW's first range (SP, SP + 16), so the munch windows here are its; its kd_ret_core
   clears the callee-written S cells before the carry).      speed, proof
   only: zs_hide / zs_hidep / zs_show around the shadow-byte stores (zstep's store lias without the shiftr / mod / div /
   of_nat facts).
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState DslLemmas.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import NoteKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_serstr. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_serkit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serBytesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serU32A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serStrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serKeptA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serCallA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_vnvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_serKhdA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_serKkitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZSerPub.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

(** the two pieces' exits (their entries are A_serKhdA.A_SKH_ZSI / A_SKH_ZSD) *)
Definition A_ZS_IX : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x274)).   (** ZS_I's exit: mv a0,s4 *)
Definition A_ZS_DX : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x43c)).   (** ZS_D's exit: mv a0,s4 *)

(** the bytes a ZS piece appends to S's stream, from the field VALUES (mo: the message, None for a NULL msg) *)
Definition zs_hd_outA (tag n tin tout adl dt : Z) (mo : option (list Z)) : list Z :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_tag tag
  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_u32 n
  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_u64 tin
  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_u64 tout
  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_u64 adl
  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_i64 dt
  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_str mo.

(** ... which is ZSerPub.ser_zhead when the values are the zstrm record's fields and mo its message *)
Lemma zs_hd_out_zhead : forall (tag n : Z) (z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm) (mo : option (list Z)),
  mo = (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_msg z =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_NULL then None
        else Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_msg z))) ->
  zs_hd_outA tag n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_total_in z)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_total_out z)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_adler z)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_data_type z) mo
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZSerPub.ser_zhead tag n z.
Proof.
  intros tag n z mo ->. unfold zs_hd_outA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZSerPub.ser_zhead,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ser_msg.
  rewrite <- ?app_assoc. reflexivity.
Qed.

(**      speed (             ): zstep's store bookkeeping runs ~12 lias whose zify pass walks every hypothesis (Ltac
    profile: 94% of a 3.5 s shadow store in zify_spec_premise over the context); for the store, the hypotheses with
    shiftr / mod / div / Z.of_nat terms are hidden under zs_hid (lia does not look inside it) and shown again after *)
Local Definition zs_hid (P : Prop) : Prop := P.
Local Ltac zs_hide :=
  repeat match goal with
  | H : ?P |- _ =>
      lazymatch type of P with Prop =>
      lazymatch P with
      | zs_hid _ => fail
      | context [Z.shiftr _ _] => change P with (zs_hid P) in H
      | context [Z.modulo _ _] => change P with (zs_hid P) in H
      | context [Z.div _ _] => change P with (zs_hid P) in H
      | context [Z.of_nat _] => change P with (zs_hid P) in H
      end end
  end.
(** the same, with the 2 ^ k bounds hidden too (the first store: the entry context carries every bound as a power) *)
Local Ltac zs_hidep :=
  zs_hide;
  repeat match goal with
  | H : ?P |- _ =>
      lazymatch type of P with Prop =>
      lazymatch P with
      | zs_hid _ => fail
      | context [Z.pow _ _] => change P with (zs_hid P) in H
      end end
  end.
Local Ltac zs_show := unfold zs_hid in *.

Section ZsA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI.

  (** ZS_I: f_dsl_serialize + 0x15c -> + 0x274 (K_INF). At the entry (KI_HEAD's exit, A_serKhdA.ki_hdA): a0 = 1,
      a1 = F0 + 32 (the tag local), s3 = S, s4 = pv (the z_stream), s6 = n, s9 = shadow F0, s10 = F0, s11 = SHB; the tag
      local's shadow byte (4) -8; the other locals' bytes h6 .. h14 as the HEAD left them. At the exit: S's stream grown by
      zs_hd_outA 73 n .. (msg), byte 4 back to -8, the other bytes unchanged; s6 and the temporaries written *)
  Lemma zs_iA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z))
      (S SP F0 lo W1 pv n tin tout adl dt mp h6 h8 h10 h12 h14 : Z) (str slack : list byte) (s : list Z)
      (m0 m : mem) (FLW : word) (F : bvmap 5 word) (fc : bv 32)
      (y1 x3 y5 y6 y7 x8 x9 y12 y13 y14 y15 y16 y17 x18 x21 x23 x24 y28 y29 y30 y31 : word),
    kgeoA L RNG LB LB1 WT S SP F0 lo W1 ->
    kobjA AI L RNG st LB LB1 WT SP F0 pv 112 m0 ->
    rw_cells psegs m0 (pv + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz tin)] -> rw_cells psegs m0 (pv + 40) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz tout)] ->
    rw_cells psegs m0 (pv + 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz mp)] -> rw_cells psegs m0 (pv + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz dt)] ->
    rw_cells psegs m0 (pv + 96) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz adl)] ->
    0 <= n < 2^64 -> 0 <= tin < 2^64 -> 0 <= tout < 2^64 -> 0 <= adl < 2^64 -> -2^31 <= dt < 2^31 ->
    kstrA AI L RNG st LB LB1 WT SP lo m0 mp str slack ->
    kinvA AI L RNG st LB LB1 WT S SP F0 lo W1 FLW (-8) h6 h8 h10 h12 h14 m0 m s ->
    (forall (m' : mem) (b1 b5 b6 b7 b10 b11 b12 b13 b14 b15 b16 b17 b22 b28 b29 b30 b31 : word),
       kinvA AI L RNG st LB LB1 WT S SP F0 lo W1 FLW (-8) h6 h8 h10 h12 h14 m0 m'
         (s ++ zs_hd_outA 73 n tin tout adl dt (if mp =? 0 then None else Some (map bv_unsigned str))) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
            (mkR b1 (wz SP) x3 (wz RATP_A) b5 b6 b7 x8 x9 b10 b11 b12 b13 b14 b15 b16 b17
                 x18 (wz S) (wz pv) x21 b22 x23 x24 (wz (shadow_of F0)) (wz F0) (wz SHB) b28 b29 b30 b31)
            F (wz A_ZS_IX) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR y1 (wz SP) x3 (wz RATP_A) y5 y6 y7 x8 x9 (wz 1) (wz (F0 + 32)) y12 y13 y14 y15 y16 y17
              x18 (wz S) (wz pv) x21 (wz n) x23 x24 (wz (shadow_of F0)) (wz F0) (wz SHB) y28 y29 y30 y31)
         F (wz A_SKH_ZSI) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until y31. intros GEO POBJ C_tin C_tout C_mp C_dt C_adl NR TR TOR AR DR STRB INV K.
    destruct GEO as (G & WB & INF & F0P & F64 & SPS & INC & OWNK & SUBW & CALK & STRK).
    destruct POBJ as (PKEPT & PSZF & PSO & P0 & P8 & P47 & RP & RPS).
    change (112 / 8) with 14 in RPS.
    destruct INV as (CM & KP & WMA & SC & FRM).
    unfold A_SKH_ZSI, A_ZS_IX in *.
    destruct FRM as ((hd & HDR) & (t32 & T32) & (t48 & T48) & (d64 & D64) & (d80 & D80) & (d96 & D96) & (d112 & D112)
                     & TAIL & SHC).
    pose proof G as (S8 & SH & S47 & SPS1 & SP32 & LOI & LOA & LOW & W32 & SPH & LK & FKR & HTOP & SMF & RSTK & RIMG & RFK & RS & RQS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu.
    pose proof (kd_factsA AI RNG L st LB1 S SP F0 lo W1 m G ltac:(lia) INF F0P F64 SPS CM) as (FLO & SBR & RFB & RSF & OWNF & REALO).
    assert (OUT5 : forall x, (x < SP - 16 \/ SP <= x) -> (x < S \/ S + 20 <= x) ->
              outside [(S, S + 20); (SP - 16, SP)] x)
      by (intros x H1 H2; cbn [outside]; repeat split; try exact I; lia).
    assert (C_tin' : id (rw_cells psegs m0 (pv + 16) [C8 (wz tin)])) by exact C_tin. clear C_tin.
    assert (C_tout' : id (rw_cells psegs m0 (pv + 40) [C8 (wz tout)])) by exact C_tout. clear C_tout.
    assert (C_mp' : id (rw_cells psegs m0 (pv + 48) [C8 (wz mp)])) by exact C_mp. clear C_mp.
    assert (C_dt' : id (rw_cells psegs m0 (pv + 88) [C4 (wz dt)])) by exact C_dt. clear C_dt.
    assert (C_adl' : id (rw_cells psegs m0 (pv + 96) [C8 (wz adl)])) by exact C_adl. clear C_adl.
    unfold kownW in OWNK, PSO, OWNF.
    remember (shadow_of F0) as SHF eqn:HSHF in *.
    unfold kshpA in SHC. cbn [map] in SHC.
    unfold A_serU32A.scellsA in SC.
    unfold zs_hd_outA in K.
    pose proof (munch_refl [(SP, SP + 16); (F0, F0 + 128); (SHF, SHF + 16)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    pose proof CM as (_ & MI & _).
    (* sb a0,4(s9): the tag local in scope ; li a0,73 ; sb a0,0(a1) ; li a2,1 ; mv a0,s3 ; jal dsl_ser_bytes *)
    assert (BND47 : SP <= 140737488355328) by (clear - SPH; lia).
    zs_hidep.
    zstep. all: try rewrite le1_Z. all: try mem_after_store.
    zs_show. clear BND47.
    zstep.
    zstep. all: try rewrite le1_Z. all: try mem_after_store.
    zstep. zstep. zstep.
    kd_tagcall (A_serCallA.ser_bytes_cA AI) G OWNF OWNK F0 32 4%nat 4 SHF HSHF F0P F64 RFB RSF.
    gz_bytesret CALK OUT5.
    lazymatch goal with SCx : A_serU32A.scellsA _ _ (_ ++ map bv_unsigned [?c]) |- _ =>
      replace (map bv_unsigned [c]) with (DslState.ser_tag 73) in SCx by reflexivity end.
    (* li a0,-8 ; sb a0,4(s9): the tag local out of scope ; sext.w a1,s6 ; mv a0,s3 ; jal dsl_ser_u32 (n) *)
    gz_scu. zstep.
    replace (Z_to_bv 64 (-8)) with (Z_to_bv 64 18446744073709551608) by (apply Z_to_bv_eqm; reflexivity).
    zs_hide.
    zstep. all: try rewrite le1_Z. all: try mem_after_store.
    zs_show.
    zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    lazymatch goal with SCx : A_serU32A.scellsA _ _ _ |- _ => rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serstr.ser_u32_swrap, ?Z.add_0_r in SCx end.
    kd_hsz PSZF.
    (* beqz s4 (pv <> NULL: not taken) ; and a0,s4,7 ; bnez a0 (pv 8-aligned: not taken) *)
    zstep. brF_f Br. clear Br.
    zstep.
    replace (Z.land pv 7) with 0
      by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2 ^ 3) with 8; symmetry; exact P8).
    zstep. if_false.
    (* total_in: add a0,s4,16 ; srl ; add ; lbu ; bnez (not taken) ; ld s6,16(s4) ; sext.w a1,s6 ; mv a0,s3 ; jal ;
       sra a1,s6,32 ; mv a0,s3 ; jal *)
    zstep. zstep. zstep. shr3_lit pv 16. kd_hsh PSO pv 112 2. zstep. zstep. if_false.
    gz_hcl C_tin' OWNK PKEPT. zstep. clear HC. zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    gz_mu64 tin. kd_hsz PSZF.
    (* total_out *)
    zstep. zstep. zstep. shr3_lit pv 40. kd_hsh PSO pv 112 5. zstep. zstep. if_false.
    gz_hcl C_tout' OWNK PKEPT. zstep. clear HC. zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    gz_mu64 tout. kd_hsz PSZF.
    (* adler *)
    zstep. zstep. zstep. shr3_lit pv 96. kd_hsh PSO pv 112 12. zstep. zstep. if_false.
    gz_hcl C_adl' OWNK PKEPT. zstep. clear HC. zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    gz_mu64 adl. kd_hsz PSZF.
    (* data_type: add a0,s4,88 ; srl ; add ; lb ; bnez (not taken) ; lw s6,88(s4) ; mv a0,s3 ; mv a1,s6 ; jal ;
       sra a1,s6,31 ; mv a0,s3 ; jal *)
    zstep. zstep. zstep. shr3_lit pv 88. kd_hsh PSO pv 112 11. zstep. zstep. if_false.
    gz_hcl C_dt' OWNK PKEPT. zstep. clear HC. zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    gz_mi64 dt. kd_hsz PSZF.
    (* msg: add a0,s4,48 ; srl ; add ; lbu ; bnez (not taken) ; ld a1,48(s4) ; mv a0,s3 ; jal dsl_ser_str *)
    zstep. zstep. zstep. shr3_lit pv 48. kd_hsh PSO pv 112 6. zstep. zstep. if_false.
    gz_hcl C_mp' OWNK PKEPT. zstep. clear HC. zstep. zstep.
    gz_strcall (kd_str_callA AI HSM0 FREL FFLAG) G OWNF OWNK mp str slack STRB INC STRK.
    kd_strret OWNK SUBW INC REALO INF HSHF F0.
    lazymatch goal with SCx : A_serU32A.scellsA _ _ _ |- _ => rewrite <- !app_assoc in SCx end.
    gz_scu.
    kd_done K SHF F0 G OWNF OWNK.
  Qed.

  (** ZS_D: f_dsl_serialize + 0x324 -> + 0x43c (K_DEF): as ZS_I with the tag local at F0 + 48 (a1), tag 68, its shadow
      byte 6 (h4 .. h14 the other locals' bytes, as KD_HEAD left them) *)
  Lemma zs_dA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z))
      (S SP F0 lo W1 pv n tin tout adl dt mp h4 h8 h10 h12 h14 : Z) (str slack : list byte) (s : list Z)
      (m0 m : mem) (FLW : word) (F : bvmap 5 word) (fc : bv 32)
      (y1 x3 y5 y6 y7 x8 x9 y12 y13 y14 y15 y16 y17 x18 x21 x23 x24 y28 y29 y30 y31 : word),
    kgeoA L RNG LB LB1 WT S SP F0 lo W1 ->
    kobjA AI L RNG st LB LB1 WT SP F0 pv 112 m0 ->
    rw_cells psegs m0 (pv + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz tin)] -> rw_cells psegs m0 (pv + 40) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz tout)] ->
    rw_cells psegs m0 (pv + 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz mp)] -> rw_cells psegs m0 (pv + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz dt)] ->
    rw_cells psegs m0 (pv + 96) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz adl)] ->
    0 <= n < 2^64 -> 0 <= tin < 2^64 -> 0 <= tout < 2^64 -> 0 <= adl < 2^64 -> -2^31 <= dt < 2^31 ->
    kstrA AI L RNG st LB LB1 WT SP lo m0 mp str slack ->
    kinvA AI L RNG st LB LB1 WT S SP F0 lo W1 FLW h4 (-8) h8 h10 h12 h14 m0 m s ->
    (forall (m' : mem) (b1 b5 b6 b7 b10 b11 b12 b13 b14 b15 b16 b17 b22 b28 b29 b30 b31 : word),
       kinvA AI L RNG st LB LB1 WT S SP F0 lo W1 FLW h4 (-8) h8 h10 h12 h14 m0 m'
         (s ++ zs_hd_outA 68 n tin tout adl dt (if mp =? 0 then None else Some (map bv_unsigned str))) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
            (mkR b1 (wz SP) x3 (wz RATP_A) b5 b6 b7 x8 x9 b10 b11 b12 b13 b14 b15 b16 b17
                 x18 (wz S) (wz pv) x21 b22 x23 x24 (wz (shadow_of F0)) (wz F0) (wz SHB) b28 b29 b30 b31)
            F (wz A_ZS_DX) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR y1 (wz SP) x3 (wz RATP_A) y5 y6 y7 x8 x9 (wz 1) (wz (F0 + 48)) y12 y13 y14 y15 y16 y17
              x18 (wz S) (wz pv) x21 (wz n) x23 x24 (wz (shadow_of F0)) (wz F0) (wz SHB) y28 y29 y30 y31)
         F (wz A_SKH_ZSD) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until y31. intros GEO POBJ C_tin C_tout C_mp C_dt C_adl NR TR TOR AR DR STRB INV K.
    destruct GEO as (G & WB & INF & F0P & F64 & SPS & INC & OWNK & SUBW & CALK & STRK).
    destruct POBJ as (PKEPT & PSZF & PSO & P0 & P8 & P47 & RP & RPS).
    change (112 / 8) with 14 in RPS.
    destruct INV as (CM & KP & WMA & SC & FRM).
    unfold A_SKH_ZSD, A_ZS_DX in *.
    destruct FRM as ((hd & HDR) & (t32 & T32) & (t48 & T48) & (d64 & D64) & (d80 & D80) & (d96 & D96) & (d112 & D112)
                     & TAIL & SHC).
    pose proof G as (S8 & SH & S47 & SPS1 & SP32 & LOI & LOA & LOW & W32 & SPH & LK & FKR & HTOP & SMF & RSTK & RIMG & RFK & RS & RQS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu.
    pose proof (kd_factsA AI RNG L st LB1 S SP F0 lo W1 m G ltac:(lia) INF F0P F64 SPS CM) as (FLO & SBR & RFB & RSF & OWNF & REALO).
    assert (OUT5 : forall x, (x < SP - 16 \/ SP <= x) -> (x < S \/ S + 20 <= x) ->
              outside [(S, S + 20); (SP - 16, SP)] x)
      by (intros x H1 H2; cbn [outside]; repeat split; try exact I; lia).
    assert (C_tin' : id (rw_cells psegs m0 (pv + 16) [C8 (wz tin)])) by exact C_tin. clear C_tin.
    assert (C_tout' : id (rw_cells psegs m0 (pv + 40) [C8 (wz tout)])) by exact C_tout. clear C_tout.
    assert (C_mp' : id (rw_cells psegs m0 (pv + 48) [C8 (wz mp)])) by exact C_mp. clear C_mp.
    assert (C_dt' : id (rw_cells psegs m0 (pv + 88) [C4 (wz dt)])) by exact C_dt. clear C_dt.
    assert (C_adl' : id (rw_cells psegs m0 (pv + 96) [C8 (wz adl)])) by exact C_adl. clear C_adl.
    unfold kownW in OWNK, PSO, OWNF.
    remember (shadow_of F0) as SHF eqn:HSHF in *.
    unfold kshpA in SHC. cbn [map] in SHC.
    unfold A_serU32A.scellsA in SC.
    unfold zs_hd_outA in K.
    pose proof (munch_refl [(SP, SP + 16); (F0, F0 + 128); (SHF, SHF + 16)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    pose proof CM as (_ & MI & _).
    (* sb a0,6(s9): the tag local in scope ; li a0,68 ; sb a0,0(a1) ; li a2,1 ; mv a0,s3 ; jal dsl_ser_bytes *)
    assert (BND47 : SP <= 140737488355328) by (clear - SPH; lia).
    zs_hidep.
    zstep. all: try rewrite le1_Z. all: try mem_after_store.
    zs_show. clear BND47.
    zstep.
    zstep. all: try rewrite le1_Z. all: try mem_after_store.
    zstep. zstep. zstep.
    kd_tagcall (A_serCallA.ser_bytes_cA AI) G OWNF OWNK F0 48 6%nat 6 SHF HSHF F0P F64 RFB RSF.
    gz_bytesret CALK OUT5.
    lazymatch goal with SCx : A_serU32A.scellsA _ _ (_ ++ map bv_unsigned [?c]) |- _ =>
      replace (map bv_unsigned [c]) with (DslState.ser_tag 68) in SCx by reflexivity end.
    (* li a0,-8 ; sb a0,6(s9): the tag local out of scope ; sext.w a1,s6 ; mv a0,s3 ; jal dsl_ser_u32 (n) *)
    gz_scu. zstep.
    replace (Z_to_bv 64 (-8)) with (Z_to_bv 64 18446744073709551608) by (apply Z_to_bv_eqm; reflexivity).
    zs_hide.
    zstep. all: try rewrite le1_Z. all: try mem_after_store.
    zs_show.
    zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    lazymatch goal with SCx : A_serU32A.scellsA _ _ _ |- _ => rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serstr.ser_u32_swrap, ?Z.add_0_r in SCx end.
    kd_hsz PSZF.
    (* beqz s4 (not taken) ; and a0,s4,7 ; bnez a0 (not taken) *)
    zstep. brF_f Br. clear Br.
    zstep.
    replace (Z.land pv 7) with 0
      by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2 ^ 3) with 8; symmetry; exact P8).
    zstep. if_false.
    (* total_in *)
    zstep. zstep. zstep. shr3_lit pv 16. kd_hsh PSO pv 112 2. zstep. zstep. if_false.
    gz_hcl C_tin' OWNK PKEPT. zstep. clear HC. zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    gz_mu64 tin. kd_hsz PSZF.
    (* total_out *)
    zstep. zstep. zstep. shr3_lit pv 40. kd_hsh PSO pv 112 5. zstep. zstep. if_false.
    gz_hcl C_tout' OWNK PKEPT. zstep. clear HC. zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    gz_mu64 tout. kd_hsz PSZF.
    (* adler *)
    zstep. zstep. zstep. shr3_lit pv 96. kd_hsh PSO pv 112 12. zstep. zstep. if_false.
    gz_hcl C_adl' OWNK PKEPT. zstep. clear HC. zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    gz_mu64 adl. kd_hsz PSZF.
    (* data_type *)
    zstep. zstep. zstep. shr3_lit pv 88. kd_hsh PSO pv 112 11. zstep. zstep. if_false.
    gz_hcl C_dt' OWNK PKEPT. zstep. clear HC. zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    zstep. zstep. zstep.
    kd_u32call (A_serCallA.ser_u32_cA AI HSM0 FREL FFLAG) G OWNF OWNK. kd_u32ret OWNK SUBW INC REALO INF HSHF F0.
    gz_mi64 dt. kd_hsz PSZF.
    (* msg *)
    zstep. zstep. zstep. shr3_lit pv 48. kd_hsh PSO pv 112 6. zstep. zstep. if_false.
    gz_hcl C_mp' OWNK PKEPT. zstep. clear HC. zstep. zstep.
    gz_strcall (kd_str_callA AI HSM0 FREL FFLAG) G OWNF OWNK mp str slack STRB INC STRK.
    kd_strret OWNK SUBW INC REALO INF HSHF F0.
    lazymatch goal with SCx : A_serU32A.scellsA _ _ _ |- _ => rewrite <- !app_assoc in SCx end.
    gz_scu.
    kd_done K SHF F0 G OWNF OWNK.
  Qed.
End ZsA.
