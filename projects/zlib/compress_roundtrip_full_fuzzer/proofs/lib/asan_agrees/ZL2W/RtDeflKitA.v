(** * ZL2W.RtDeflKitA — the AX deflate bridge's rep kit (              ,           ; route (V), the BPRE / BPOST
      rep pieces of ZL2W/RtDeflJKA).  NEW.  Pure rep reasoning over the round trip's ASan image, no runtime facts.

    - [dl_ioA L ni no]: the layout with the call's input / output pointers (P.Z_deflate's dl_io, restated here so the
      kit does not load P.Z_deflate);
    - [DSTAGs_ioA] / [DSTAGs_ioA_back]: the state's sized rep does not read the input / output pointers;
    - [zMA]: the call's stream record from the K pre's public cells (totals) and the rep's private cells (msg,
      data_type, adler);
    - [DREPAGs_callA]: RtM0DRepA's [DREPqAGs] plus the K pre's [zpub] cells give the donor's [DREPAGs] at the call
      state [set_strm sa (cstrm_of_call (mkZCall inp room (zMA ..)))], at [dl_ioA L P Q];
    - [din_callA] / [dout_callA]: the caller's input bytes and output bytes as the donor's din / dout at the call;
    - [drep_backA] / [dout_backA]: the donor's post rep split back into the K post's public cells, the private cells
      and the state's sized rep; the output buffer's bytes. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Arr Mem Cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A Require Import Shadow ZG_dview ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA RtM2Run RtM2Defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation asegs := RtImageA.rta_psegs.
(* kitfix4 alias stage: Module ZHK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit expanded *)
(* kitfix4 alias stage: Module RRun := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2Run expanded *)

(** ** 1. The layout at the call *)
Definition dl_ioA (L : dlay) (ni no : Z) : dlay :=
  mkDL (dl_S L) (dl_As L) (dl_Aw L) (dl_Ap L) (dl_Ah L) (dl_Ab L) ni no.

Local Ltac sp_c1 :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ~ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         end.
Local Ltac sp_c2 :=
  repeat match goal with
         | H : _ <> _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : _ = _ \/ _ |- _ => clear H
         | H : _ \/ _ = _ |- _ => clear H
         end.
Local Ltac sp_l0 := solve [ sp_c1; Zify.zify; xlia Lia.zchecker ].
Local Ltac sp_d1 :=
  first [ sp_l0
        | match goal with
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              lazymatch G with context [B] => lazymatch G with context [D] =>
                solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ] end end
          end
        | match goal with
          | H : _ \/ _ \/ _ |- _ => solve [ let K := fresh "spK" in destruct H as [K|[K|K]]; sp_l0 ]
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              first [ lazymatch G with context [B] => idtac end | lazymatch G with context [D] => idtac end ];
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          | H : _ \/ _ |- _ =>
              lazymatch type of H with _ <= _ \/ _ <= _ => fail | _ => idtac end;
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          end ].
Local Ltac sp_cj :=
  idtac;
  lazymatch goal with
  | |- True => exact I
  | |- _ /\ _ => split; [ sp_d1 | sp_cj ]
  | |- _ => sp_d1
  end.
Local Ltac Lia.lia ::=
  idtac;
  lazymatch goal with
  | |- _ => first [ solve [ sp_cj ]
                  | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                  | Zify.zify; xlia Lia.zchecker ]
  end.
Lemma dl_ioA_S : forall L ni no, dl_S (dl_ioA L ni no) = dl_S L. Proof. reflexivity. Qed.
Lemma dl_ioA_NI : forall L ni no, dl_NI (dl_ioA L ni no) = ni. Proof. reflexivity. Qed.
Lemma dl_ioA_NO : forall L ni no, dl_NO (dl_ioA L ni no) = no. Proof. reflexivity. Qed.

Lemma dlay_okAG_ioA : forall I L WS HS LB ni no, dlay_okAG I L WS HS LB -> dlay_okAG I (dl_ioA L ni no) WS HS LB.
Proof.
  intros I L WS HS LB ni no H. destruct L as [LS LAs LAw LAp LAh LAb LNI LNO]. unfold dl_ioA.
  destruct H. constructor; cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab] in *; assumption.
Qed.

Lemma dlay_okAG_ioA_back : forall I L WS HS LB ni no, dlay_okAG I (dl_ioA L ni no) WS HS LB -> dlay_okAG I L WS HS LB.
Proof.
  intros I L WS HS LB ni no H. destruct L as [LS LAs LAw LAp LAh LAb LNI LNO]. unfold dl_ioA in H.
  destruct H. constructor; cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab] in *; assumption.
Qed.

Lemma DSTAGs_ioA : forall I segs (m : mem) L s WS HS LB ni no,
  DSTAGs I segs m L s WS HS LB -> DSTAGs I segs m (dl_ioA L ni no) s WS HS LB.
Proof.
  intros I segs m L s WS HS LB ni no [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay Hgeo Hsz].
  pose proof (dlay_okAG_ioA I L WS HS LB ni no Hlay) as Hlay'.
  destruct L as [LS LAs LAw LAp LAh LAb LNI LNO]. unfold dl_ioA in *. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab] in *.
  constructor; [exact HA| exact HB0| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap
               | exact Hdep| exact Hwin| exact Hprev| exact Hhead| exact Hpend| exact Hlens| exact Hlay'| exact Hgeo
               | exact Hsz].
Qed.

Lemma DSTAGs_ioA_back : forall I segs (m : mem) L s WS HS LB ni no,
  DSTAGs I segs m (dl_ioA L ni no) s WS HS LB -> DSTAGs I segs m L s WS HS LB.
Proof.
  intros I segs m L s WS HS LB ni no [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay Hgeo Hsz].
  pose proof (dlay_okAG_ioA_back I L WS HS LB ni no Hlay) as Hlay'.
  destruct L as [LS LAs LAw LAp LAh LAb LNI LNO]. unfold dl_ioA in *. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab] in *.
  constructor; [exact HA| exact HB0| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap
               | exact Hdep| exact Hwin| exact Hprev| exact Hhead| exact Hpend| exact Hlens| exact Hlay'| exact Hgeo
               | exact Hsz].
Qed.

(** the state's sized rep does not read the stream *)
Lemma DSTAGs_set_strmA : forall I segs (m : mem) L s c WS HS LB,
  DSTAGs I segs m L s WS HS LB -> DSTAGs I segs m L (set_strm s c) WS HS LB.
Proof.
  intros I segs m L s c WS HS LB H. apply DSTAGs_set_strm; [| exact H]. intros HB. exact HB.
Qed.

(** ** 2. The stream at the call *)

(** the call's stream record: the totals from the public cells, msg / data_type / adler from the private ones *)
Definition zMA (tin tout : Z) (z : zstrm) : zstrm := ZIface.mkZS tin tout (zs_adler z) (zs_data_type z) (zs_msg z).

Definition callA (inp : list Z) (room tin tout : Z) (z : zstrm) : ZCall := mkZCall inp room (zMA tin tout z).

Lemma cells_size_zpub : forall P n tin Q room tout p1 p2, cells_size (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2Run.zpub P n tin Q room tout p1 p2) = 48%nat.
Proof. reflexivity. Qed.

Lemma dzs_callA : forall I (m : mem) L (P Q : Z) (inp : list Z) (room tin tout : Z) (z : zstrm) p1 p2,
  rw_cells asegs m (dl_S L) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2Run.zpub P (zlength inp) tin Q room tout p1 p2) ->
  dzq I asegs m L z ->
  dzs I asegs m (dl_ioA L P Q) (cstrm_of_call (callA inp room tin tout z)).
Proof.
  intros I m L P Q inp room tin tout z p1 p2 HP (p3 & resv & HQ). exists p1, p2, p3, resv.
  unfold zs_call_cells. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.rw_cells_app. split.
  - unfold dl_ioA. cbn [dl_S dl_NI dl_NO cstrm_of_call callA zc_input zc_avail_out zc_strm zMA cs_next_in cs_avail_in
                        cs_total_in cs_out_rev cs_avail_out cs_total_out zs_total_in zs_total_out length].
    rewrite !Z.add_0_r. exact HP.
  - unfold dl_ioA. cbn [dl_S dl_As cstrm_of_call callA zc_strm zMA cs_msg cs_data_type cs_adler zs_msg zs_data_type zs_adler].
    rewrite cells_size_zpub. exact HQ.
Qed.

(** the donor's rep at the call state *)
Lemma DREPAGs_callA : forall I (m : mem) L (sa : deflate_state) WS HS LB (z : zstrm) (P Q : Z) (inp : list Z)
    (room tin tout : Z) p1 p2,
  DREPqAGs I asegs m L sa WS HS LB z ->
  rw_cells asegs m (dl_S L) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2Run.zpub P (zlength inp) tin Q room tout p1 p2) ->
  DREPAGs I asegs m (dl_ioA L P Q) (set_strm sa (cstrm_of_call (callA inp room tin tout z))) WS HS LB.
Proof.
  intros I m L sa WS HS LB z P Q inp room tin tout p1 p2 (ZQ & DST) HP. split.
  - cbn [ds_strm set_strm]. exact (dzs_callA I m L P Q inp room tin tout z p1 p2 HP ZQ).
  - apply DSTAGs_ioA. apply DSTAGs_set_strmA. exact DST.
Qed.

(** the caller's input and output buffers *)
Lemma din_callA : forall (m : mem) L (P Q : Z) (inp : list Z),
  bytes_at asegs m P (RtM2Defs.zbytes inp) -> din asegs m (dl_ioA L P Q) inp.
Proof. intros m L P Q inp H. unfold din, dl_ioA. cbn [dl_NI]. exact H. Qed.

Lemma dout_callA : forall (m : mem) L (P Q : Z) (rest0 : list byte) (zc : ZCall),
  u8arr asegs m Q rest0 -> dout asegs m (dl_ioA L P Q) rest0 (cstrm_of_call zc).
Proof.
  intros m L P Q rest0 zc H. unfold dout, outv, dl_ioA. cbn [dl_NO cstrm_of_call cs_out_rev rev length skipn app].
  exact H.
Qed.

(** ** 3. Back at the post *)

Lemma drep_backA : forall I (m : mem) L (P Q : Z) (x : deflate_state) WS HS LB,
  DREPAGs I asegs m (dl_ioA L P Q) x WS HS LB ->
  (exists p1 p2, rw_cells asegs m (dl_S L)
                   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2Run.zpub (P + cs_next_in (ds_strm x)) (cs_avail_in (ds_strm x)) (cs_total_in (ds_strm x))
                              (Q + Z.of_nat (length (cs_out_rev (ds_strm x)))) (cs_avail_out (ds_strm x))
                              (cs_total_out (ds_strm x)) p1 p2))
  /\ dzq I asegs m L (zstrm_of_cs (ds_strm x))
  /\ DSTAGs I asegs m L x WS HS LB.
Proof.
  intros I m L P Q x WS HS LB ((p1 & p2 & p3 & resv & HC) & DST).
  unfold zs_call_cells in HC. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.rw_cells_app in HC. destruct HC as [H1 H2].
  split; [exists p1, p2; unfold dl_ioA in H1; cbn [dl_S dl_NI dl_NO] in H1; exact H1|].
  split; [| exact (DSTAGs_ioA_back I asegs m L x WS HS LB P Q DST)].
  exists p3, resv. unfold dl_ioA in H2. cbn [dl_S dl_As] in H2. unfold zstrm_of_cs. cbn [zs_msg zs_data_type zs_adler].
  change (Z.of_nat (cells_size _)) with 48 in H2. exact H2.
Qed.

Lemma dout_backA : forall (m : mem) L (P Q : Z) (rest0 : list byte) (c : cstrm),
  dout asegs m (dl_ioA L P Q) rest0 c -> u8arr asegs m Q (outv rest0 c).
Proof. intros m L P Q rest0 c H. unfold dout, dl_ioA in H. cbn [dl_NO] in H. exact H. Qed.

(** the stream's cells as one raw block (the K post's [rw_cells .. S [CB 112 j]]) *)
Lemma rw_cells_CBA : forall (m : mem) A cs, rw_cells asegs m A cs -> exists j, rw_cells asegs m A [CB (cells_size cs) j].
Proof.
  intros m A cs H. exists (cells_bytes cs). pose proof H as [[W _] _].
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.rw_cells_recast m A cs); [exact H| |].
  - cbn [cells_wf cell_wf]. split; [exact (cells_bytes_length cs W)| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity.
Qed.

(** ** 4. The donor's input / output separation, from plain arithmetic facts (kept apart from the bridge's large
    context, where one lia over every hypothesis is slow): the room [Q, Q + nout) inside a chunk [gq, gq + kq)
    apart from the five blocks and from the stream's frame, below lo, outside the image and the shadow; the input
    [P, P + nin) when nonempty in a chunk apart from all of those. *)
Lemma dio_ofA : forall I L (WS HS LB P nin Q nout lo sp gq kq f fz : Z),
  0 < gq -> gq + kq <= lo -> (gq + kq <= 0x10000 \/ di_top I <= gq) -> gq <= Q -> Q + nout <= gq + kq -> 0 <= nout ->
  (dl_Ab L + 4 * LB <= gq \/ gq + kq <= dl_Ab L) -> (dl_Ah L + 2 * HS <= gq \/ gq + kq <= dl_Ah L) ->
  (dl_Ap L + 2 * WS <= gq \/ gq + kq <= dl_Ap L) -> (dl_Aw L + 2 * WS <= gq \/ gq + kq <= dl_Aw L) ->
  (dl_As L + 5968 <= gq \/ gq + kq <= dl_As L) ->
  f <= dl_S L -> dl_S L + 112 <= f + fz - 8 -> (f + fz <= gq \/ gq + kq <= f) ->
  (gq + kq <= shad 0 \/ shad 0x800000000000 <= gq) -> 0 <= dl_S L -> dl_S L + 112 <= 0x800000000000 ->
  0 <= nin ->
  (0 < nin -> exists pc kc, 0 < pc /\ pc + kc <= lo /\ pc <= P /\ P + nin <= pc + kc /\ pc + kc <= 2 ^ 47
      /\ (pc + kc <= gq \/ gq + kq <= pc)
      /\ (dl_Ab L + 4 * LB <= pc \/ pc + kc <= dl_Ab L) /\ (dl_Ah L + 2 * HS <= pc \/ pc + kc <= dl_Ah L)
      /\ (dl_Ap L + 2 * WS <= pc \/ pc + kc <= dl_Ap L) /\ (dl_Aw L + 2 * WS <= pc \/ pc + kc <= dl_Aw L)
      /\ (dl_As L + 5968 <= pc \/ pc + kc <= dl_As L) /\ (f + fz <= pc \/ pc + kc <= f)) ->
  dio_sepAG I (dl_ioA L P Q) WS HS LB nin nout lo sp.
Proof.
  intros I L WS HS LB P nin Q nout lo sp gq kq f fz G0 GL GI GQ1 GQ2 N0 Bb Bh Bp Bw Bs F1 F2 FR SH S0 S1 NI INP.
  unfold shad, SHB in SH.
  constructor; unfold dl_ioA; cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NI dl_NO]; unfold apart.
  - split; [exact NI|]. intros NP. destruct (INP NP) as (pc & kc & C0 & CL & C1 & C2 & C47 & CR & Cb & Ch & Cp & Cw & Cs & CF).
    unfold io_inpAG, io_low. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NI dl_NO]. unfold apart.
    repeat split; lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - unfold sh_apart, shad, SHB. Z.div_mod_to_equations. lia.
Qed.
