(** * W5D.RtcSpecA —                   (                 RTC; the boundary's (B5),               /       ).  NEW.
    The zlib K specs proved at RTCA are the K specs at RTBA:
      rta_deflate_specJK, rta_deflate_spec_fileJK (callk, GzCallJ.call_contractJ2) and rta_inflate_specJK (callkc,
      call_contractJ2c with GzCallCfA.cf_e2), RtM2ZDefsJK's three stream specs.
    Part 1 (Section SpecTransport) is abstract: given env, the budget-indexed link glk and the stream home's held
    predicate at the two runtimes, with env B <-> C, glk B <-> C, and held B -> C, each spec at C gives the spec at
    B (W5D/GzCallRtcA's callJ2_C_B / callJ2c_C_B under the spec's binders; the precondition moves by the home only).
    Part 2 (Section Inst) is the instance the tops use: env = envAX, glk = RtEnvAXLawsJK2.glk2, held = ffheldAX, at
    RTBA's and RTCA's fields; the three side conditions are RtcArA's (B1) / (B2) and [glk2_BA_CA] / [glk2_CA_BA]
    below (glk2 = envAXS at the named state + the credit / live / ceiling bounds, which RTBA and RTCA share).
    r2 (              ): over       's RtM2ZDefsJK (        ), whose deflate / deflate_file specs take the data's
    chunk predicate [cin] as their last argument (runtime-free, so it passes through unchanged); inflate unchanged.
    r3 (              , F4 r2 / r3 drafts          /          /         ): the three specs on GzCallJ3's
    call_contractJ3 / J3c (W5D/GzCallRtcJ3A's callJ3_C_B / callJ3c_C_B), with the need [cneed_..] and the F4 r2
    potentials.
    r4 (                 ,           s4a; over RtM2ZDefsJK F4 r5         ): a fake frame costs nothing, so the
    leaf specs keep only the potentials' drops: deflate takes [dpot] after [cin], inflate [ipot] after its
    held slot; opot / dpb / opb / dpc / ipb / ipc are gone, here too.  Proofs unchanged (the posts move whole). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame ITree Nodes
  Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtM2ZDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTC_rec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcArA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.GzCallJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.GzCallRtcA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.GzCallRtcJ3A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA GzCallCfA RtShome RtEnvAXLawsJK RtEnvAXLawsJK2
  RtM2ZDefsJK.
Import ListNotations.
Open Scope Z_scope.
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module ZJK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2ZDefsJK expanded *)
(* kitfix4 alias stage: Module JK2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLawsJK2 expanded *)
Local Notation mem := (word -> option byte).

(** a precondition that differs from another only at its stream-home conjunct: walk the two conjunctions together *)
Ltac walk_pre SH H :=
  lazymatch type of H with
  | _ /\ _ =>
      let H1 := fresh "Hw" in
      let H2 := fresh "Hw" in
      destruct H as [H1 H2]; split; [walk_pre SH H1 | walk_pre SH H2]
  | _ => first [exact H | exact (SH _ _ _ _ _ H)]
  end.

(** ** Part 1: the abstract transport *)
Section SpecTransport.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RTBA CE__ AR__ LAY).
Local Notation RTCA := (@RTCA CE__ AR__ LAY).
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Context {St ptr Cl : Type}.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variables envB envC : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable zstk : rt_zcallee -> Z.
Variable dsr : zDS z -> mem -> Z -> Prop.
Variable isr : zIS z -> mem -> Z -> Prop.
Variable dsown : zDS z -> list (ptr * Z).
Variable isown : zIS z -> list (ptr * Z).
Variables glkB glkC : Z -> Z -> rtsB -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable cost_d : list (ptr * Z) -> list (ptr * Z) -> ptr -> Z -> zDS z -> Z -> Z -> Z -> Z -> Z -> list Z ->
                  list byte -> list byte -> (Z * zDS z * Z * list Z) -> Z.
Variable cneed_d : list (ptr * Z) -> list (ptr * Z) -> ptr -> Z -> zDS z -> Z -> Z -> Z -> Z -> Z -> list Z ->
                  list byte -> list byte -> Z.
Variable cost_df : list (ptr * Z) -> list (ptr * Z) -> ptr -> Z -> zDS z -> Z -> Z -> Z -> Z -> Z -> list Z ->
                   list byte -> list byte -> (Z * zDS z * Z * list Z) -> Z.
Variable cneed_df : list (ptr * Z) -> list (ptr * Z) -> ptr -> Z -> zDS z -> Z -> Z -> Z -> Z -> Z -> list Z ->
                   list byte -> list byte -> Z.
Variable cost_i : list (ptr * Z) -> list (ptr * Z) -> ptr -> Z -> zIS z -> Z -> Z -> Z -> Z -> Z -> list Z ->
                  list byte -> list byte -> (Z * zIS z * Z * list Z) -> Z.
Variable cneed_i : list (ptr * Z) -> list (ptr * Z) -> ptr -> Z -> zIS z -> Z -> Z -> Z -> Z -> Z -> list Z ->
                  list byte -> list byte -> Z.
Variable need_i : list (ptr * Z) -> list (ptr * Z) -> ptr -> Z -> zIS z -> Z -> Z -> Z -> Z -> Z -> list Z ->
                  list byte -> list byte -> Z.
Variable ffr : Cl -> St -> Z -> Prop.
Variables ffheldB ffheldC : Cl -> St -> mem -> Z -> Prop.
Variable cin : Cl -> Z -> Z -> Prop.
(** F4 r5 (RtM2ZDefsJK F4 r5): the two state potentials, the charges' only F4 terms *)
Variable dpot : zDS z -> Z.
Variable ipot : zIS z -> Z.

Hypothesis EBC : forall c s m O sp tp lo, envB c s m O sp tp lo -> envC c s m O sp tp lo.
Hypothesis ECB : forall c s m O sp tp lo, envC c s m O sp tp lo -> envB c s m O sp tp lo.
Hypothesis GBC : forall k R Σ c s m O sp tp lo, glkB k R Σ c s m O sp tp lo -> glkC k R Σ c s m O sp tp lo.
Hypothesis GCB : forall k R Σ c s m O sp tp lo, glkC k R Σ c s m O sp tp lo -> glkB k R Σ c s m O sp tp lo.
Hypothesis FBC : forall c s m FF, ffheldB c s m FF -> ffheldC c s m FF.

Lemma shome_B_C : forall c s m A n, RtShome.shome ffr ffheldB c s m A n -> RtShome.shome ffr ffheldC c s m A n.
Proof.
  intros c s m A n (FF & H1 & H2 & H3). exists FF. exact (conj H1 (conj (FBC _ _ _ _ H2) H3)).
Qed.

Theorem deflate_C_B :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2ZDefsJK.rta_deflate_specJK step nexit silent MR RTCA z addr envC frame client zstk dsr dsown glkC cost_d cneed_d ffr ffheldC
    cin dpot ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2ZDefsJK.rta_deflate_specJK step nexit silent MR RTBA z addr envB frame client zstk dsr dsown glkB cost_d cneed_d ffr ffheldB
    cin dpot.
Proof.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2ZDefsJK.rta_deflate_specJK. intros H kcr rrm O1 O2 pq kq ds S P Q room fl din p1 p2 Hc.
  refine (callJ3_C_B step nexit silent MR envB envC frame (glkB kcr rrm) (glkC kcr rrm) EBC ECB (GBC kcr rrm)
            (fun r => glkB (kcr - cost_d O1 O2 pq kq ds S P Q room fl din p1 p2 r) rrm)
            (fun r => glkC (kcr - cost_d O1 O2 pq kq ds S P Q room fl din p1 p2 r) rrm)
            (fun r => GCB _ rrm) _ _ _ _ _ _ _ _ _ _ _
            (H kcr rrm O1 O2 pq kq ds S P Q room fl din p1 p2 Hc)).
  intros c s m sp a0 a1 a2 a3 a4 a5 a6 a7 HP. cbv beta in HP |- *. walk_pre shome_B_C HP.
Qed.

Theorem deflate_file_C_B :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2ZDefsJK.rta_deflate_spec_fileJK step nexit silent MR RTCA z addr envC frame client zstk dsr dsown glkC cost_df cneed_df ffr
    ffheldC cin dpot ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2ZDefsJK.rta_deflate_spec_fileJK step nexit silent MR RTBA z addr envB frame client zstk dsr dsown glkB cost_df cneed_df ffr
    ffheldB cin dpot.
Proof.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2ZDefsJK.rta_deflate_spec_fileJK. intros H kcr rrm O1 O2 pq kq ds S P Q room fl din p1 p2 Hc.
  refine (callJ3_C_B step nexit silent MR envB envC frame (glkB kcr rrm) (glkC kcr rrm) EBC ECB (GBC kcr rrm)
            (fun r => glkB (kcr - cost_df O1 O2 pq kq ds S P Q room fl din p1 p2 r) rrm)
            (fun r => glkC (kcr - cost_df O1 O2 pq kq ds S P Q room fl din p1 p2 r) rrm)
            (fun r => GCB _ rrm) _ _ _ _ _ _ _ _ _ _ _
            (H kcr rrm O1 O2 pq kq ds S P Q room fl din p1 p2 Hc)).
  intros c s m sp a0 a1 a2 a3 a4 a5 a6 a7 HP. cbv beta in HP |- *. walk_pre shome_B_C HP.
Qed.

Theorem inflate_C_B :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2ZDefsJK.rta_inflate_specJK step nexit silent MR RTCA z addr envC frame client zstk isr isown glkC cost_i cneed_i need_i ffr
    ffheldC ipot ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2ZDefsJK.rta_inflate_specJK step nexit silent MR RTBA z addr envB frame client zstk isr isown glkB cost_i cneed_i need_i ffr
    ffheldB ipot.
Proof.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2ZDefsJK.rta_inflate_specJK. intros H kcr rrm O1 O2 pq kq is S P Q room fl iin p1 p2 Hc Hn.
  refine (callJ3c_C_B step nexit silent MR envB envC frame (glkB kcr rrm) (glkC kcr rrm) EBC ECB (GBC kcr rrm)
            GzCallCfA.cf_e2
            (fun r => glkB (kcr - cost_i O1 O2 pq kq is S P Q room fl iin p1 p2 r) rrm)
            (fun r => glkC (kcr - cost_i O1 O2 pq kq is S P Q room fl iin p1 p2 r) rrm)
            (fun r => GCB _ rrm) _ _ _ _ _ _ _ _ _ _ _
            (H kcr rrm O1 O2 pq kq is S P Q room fl iin p1 p2 Hc Hn)).
  intros c s m sp a0 a1 a2 a3 a4 a5 a6 a7 HP. cbv beta in HP |- *. walk_pre shome_B_C HP.
Qed.
End SpecTransport.

(** ** Part 2: the instance (env = envAX, glk = glk2, held = ffheldAX at the runtime's own fields) *)
Section Inst.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RTBA CE__ AR__ LAY).
Local Notation RTCA := (@RTCA CE__ AR__ LAY).
Context {St ptr : Type}.
Variable addr : ptr -> Z.
Variable rt_slot5 : rtsB -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rtsB -> Z -> Z.
Variable rt_allowB : rtsB -> Prop.

Local Notation envXB := (@envAX St ptr addr rtsB (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                          (rt_ceil RTBA) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation envXC := (@envAX St ptr addr rtsB (ART RTCA) (rt_live RTCA) (rt_frames RTCA) (rt_sp0 RTCA)
                          (rt_ceil RTCA) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glk2B := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLawsJK2.glk2 St ptr RTBA addr (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                           (rt_ceil RTBA) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glk2C := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLawsJK2.glk2 St ptr RTCA addr (ART RTCA) (rt_live RTCA) (rt_frames RTCA) (rt_sp0 RTCA)
                           (rt_ceil RTCA) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation heldB := (@ffheldAX St rtsB (ART RTBA) (rt_frames RTBA) rt_flag5).
Local Notation heldC := (@ffheldAX St rtsB (ART RTCA) (rt_frames RTCA) rt_flag5).

(** glk2 = (envAXS at the named state /\ k <= credit /\ |live| <= R + |O|) /\ ceiling = USTACK_TOP; RTBA and RTCA share
    credit, live and the ceiling, so only envAXS moves (RtcArA (B1)) *)
Theorem glk2_BA_CA : forall k R Σ c s m O sp tp lo, glk2B k R Σ c s m O sp tp lo -> glk2C k R Σ c s m O sp tp lo.
Proof.
  intros k R Σ c s m O sp tp lo ((HS & Hk & Hl) & Hc).
  exact (conj (conj (envAXS_BA_CA addr rt_slot5 rt_cstatic rt_flag5 rt_allowB Σ c s m O sp tp lo HS) (conj Hk Hl)) Hc).
Qed.

Theorem glk2_CA_BA : forall k R Σ c s m O sp tp lo, glk2C k R Σ c s m O sp tp lo -> glk2B k R Σ c s m O sp tp lo.
Proof.
  intros k R Σ c s m O sp tp lo ((HS & Hk & Hl) & Hc).
  exact (conj (conj (envAXS_CA_BA addr rt_slot5 rt_cstatic rt_flag5 rt_allowB Σ c s m O sp tp lo HS) (conj Hk Hl)) Hc).
Qed.

Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable z : rt_zc (@M St) ptr.
Variable frame : rcX -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : rcX -> St -> word -> Z -> Z -> Prop.
Variable zstk : rt_zcallee -> Z.
Variable dsr : zDS z -> mem -> Z -> Prop.
Variable isr : zIS z -> mem -> Z -> Prop.
Variable dsown : zDS z -> list (ptr * Z).
Variable isown : zIS z -> list (ptr * Z).
Variable cost_d : list (ptr * Z) -> list (ptr * Z) -> ptr -> Z -> zDS z -> Z -> Z -> Z -> Z -> Z -> list Z ->
                  list byte -> list byte -> (Z * zDS z * Z * list Z) -> Z.
Variable cneed_d : list (ptr * Z) -> list (ptr * Z) -> ptr -> Z -> zDS z -> Z -> Z -> Z -> Z -> Z -> list Z ->
                  list byte -> list byte -> Z.
Variable cost_df : list (ptr * Z) -> list (ptr * Z) -> ptr -> Z -> zDS z -> Z -> Z -> Z -> Z -> Z -> list Z ->
                   list byte -> list byte -> (Z * zDS z * Z * list Z) -> Z.
Variable cneed_df : list (ptr * Z) -> list (ptr * Z) -> ptr -> Z -> zDS z -> Z -> Z -> Z -> Z -> Z -> list Z ->
                   list byte -> list byte -> Z.
Variable cost_i : list (ptr * Z) -> list (ptr * Z) -> ptr -> Z -> zIS z -> Z -> Z -> Z -> Z -> Z -> list Z ->
                  list byte -> list byte -> (Z * zIS z * Z * list Z) -> Z.
Variable cneed_i : list (ptr * Z) -> list (ptr * Z) -> ptr -> Z -> zIS z -> Z -> Z -> Z -> Z -> Z -> list Z ->
                  list byte -> list byte -> Z.
Variable need_i : list (ptr * Z) -> list (ptr * Z) -> ptr -> Z -> zIS z -> Z -> Z -> Z -> Z -> Z -> list Z ->
                  list byte -> list byte -> Z.
Variable ffr : rcX -> St -> Z -> Prop.
Variable cin : rcX -> Z -> Z -> Prop.
(** F4 r5 (RtM2ZDefsJK F4 r5): the two state potentials, the charges' only F4 terms *)
Variable dpot : zDS z -> Z.
Variable ipot : zIS z -> Z.

Theorem deflate_CA_BA :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2ZDefsJK.rta_deflate_specJK step nexit silent MR RTCA z addr envXC frame client zstk dsr dsown glk2C cost_d cneed_d ffr heldC
    cin dpot ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2ZDefsJK.rta_deflate_specJK step nexit silent MR RTBA z addr envXB frame client zstk dsr dsown glk2B cost_d cneed_d ffr heldB
    cin dpot.
Proof.
  apply deflate_C_B.
  - exact (envAX_BA_CA addr rt_slot5 rt_cstatic rt_flag5 rt_allowB).
  - exact (envAX_CA_BA addr rt_slot5 rt_cstatic rt_flag5 rt_allowB).
  - exact glk2_BA_CA.
  - exact glk2_CA_BA.
  - exact (ffheldAX_BA_CA rt_flag5).
Qed.

Theorem deflate_file_CA_BA :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2ZDefsJK.rta_deflate_spec_fileJK step nexit silent MR RTCA z addr envXC frame client zstk dsr dsown glk2C cost_df cneed_df ffr
    heldC cin dpot ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2ZDefsJK.rta_deflate_spec_fileJK step nexit silent MR RTBA z addr envXB frame client zstk dsr dsown glk2B cost_df cneed_df ffr
    heldB cin dpot.
Proof.
  apply deflate_file_C_B.
  - exact (envAX_BA_CA addr rt_slot5 rt_cstatic rt_flag5 rt_allowB).
  - exact (envAX_CA_BA addr rt_slot5 rt_cstatic rt_flag5 rt_allowB).
  - exact glk2_BA_CA.
  - exact glk2_CA_BA.
  - exact (ffheldAX_BA_CA rt_flag5).
Qed.

Theorem inflate_CA_BA :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2ZDefsJK.rta_inflate_specJK step nexit silent MR RTCA z addr envXC frame client zstk isr isown glk2C cost_i cneed_i need_i ffr
    heldC ipot ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2ZDefsJK.rta_inflate_specJK step nexit silent MR RTBA z addr envXB frame client zstk isr isown glk2B cost_i cneed_i need_i ffr
    heldB ipot.
Proof.
  apply inflate_C_B.
  - exact (envAX_BA_CA addr rt_slot5 rt_cstatic rt_flag5 rt_allowB).
  - exact (envAX_CA_BA addr rt_slot5 rt_cstatic rt_flag5 rt_allowB).
  - exact glk2_BA_CA.
  - exact glk2_CA_BA.
  - exact (ffheldAX_BA_CA rt_flag5).
Qed.
End Inst.
