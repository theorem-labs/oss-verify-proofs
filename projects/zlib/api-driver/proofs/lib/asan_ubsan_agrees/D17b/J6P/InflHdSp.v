(*         P2-E13: J6U/InflHdS.v ported to the plain image by renames (                  ), then P patches. *)
(* E13 remainder (          ,           ): the STATEMENTS of J6U's header arms with a gz_header (cv_hd v <> 0), per
               's        Q2 / Q4        (harm_stmt beside arm_stmt; hrep6 on DPImg.psegs, ZtHrepU.hrep's shape) on       's
   option A (cv_hd in icv, the J6U state head-erased). The model is InflateHead.dispatch_h on (whd w H, g); the post
   erases the head again (whd w' 0), restates the header at H (hrep6 M' H hb g'), and MFRAMEH allows the writes
   inside the header's footprint as well as MFRAME's. Proofs: J6U/InflHd*.v.
   F3 (          , 10-31,          ): harm_post also says a buffer the step cleared still holds its bytes (CLRS), so the
   loop's frame narrows to the final record (InflHdLoop, with InflHdOrd's mode order). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require Import InflInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflCtx6p.
Import ListNotations.
Local Open Scope Z_scope.

(** the header's three buffers: their addresses (the struct's pointer cells hold them while the field is Some) *)
Record hbufs : Type := HB { hb_x : Z; hb_n : Z; hb_c : Z }.

(** a pointer cell's value: the buffer's address, or Z_NULL for an absent field *)
Definition optr (p : Z) (o : option (list Z)) : Z := match o with Some _ => p | None => 0 end.

(** a buffer's bytes on DPImg.psegs (ZtHrepU.obuf_cells0's shape) *)
Definition obuf6 (M : word -> option byte) (p : Z) (o : option (list Z)) : Prop :=
  match o with
  | None => True
  | Some l => 0 < p /\ p + zlength l < 2 ^ 63 /\ zlength l < 2 ^ 16 /\ offimg p (zlength l)
              /\ Forall (fun b => 0 <= b < 256) l
              /\ cells DPImg.psegs M p 1 1 (zlength l) (fun i => nth (Z.to_nat i) l 0)
              /\ mapped M p (zlength l)
  end.

(** the 80-byte gz_header struct at H (ZtRepU.gzh_cells's fields, offsets and ranges) and its buffers *)
Definition hrep6 (M : word -> option byte) (H : Z) (hb : hbufs) (g : gz_header) : Prop :=
  0 < H /\ H mod 8 = 0 /\ H + 80 < 2 ^ 63 /\ offimg H 80 /\ mapped M H 80
  /\ cell DPImg.psegs M (H + 0) 4 (gzh_text g) /\ cell DPImg.psegs M (H + 8) 8 (gzh_time g)
  /\ cell DPImg.psegs M (H + 16) 4 (gzh_xflags g) /\ cell DPImg.psegs M (H + 20) 4 (gzh_os g)
  /\ cell DPImg.psegs M (H + 24) 8 (optr (hb_x hb) (gzh_extra g)) /\ cell DPImg.psegs M (H + 32) 4 (gzh_extra_len g)
  /\ cell DPImg.psegs M (H + 36) 4 (gzh_extra_max g) /\ cell DPImg.psegs M (H + 40) 8 (optr (hb_n hb) (gzh_name g))
  /\ cell DPImg.psegs M (H + 48) 4 (gzh_name_max g) /\ cell DPImg.psegs M (H + 56) 8 (optr (hb_c hb) (gzh_comment g))
  /\ cell DPImg.psegs M (H + 64) 4 (gzh_comm_max g) /\ cell DPImg.psegs M (H + 68) 4 (gzh_hcrc g)
  /\ cell DPImg.psegs M (H + 72) 4 (gzh_done g)
  /\ 0 <= gzh_time g < 2 ^ 64 /\ 0 <= gzh_extra_len g < 2 ^ 32 /\ 0 <= gzh_extra_max g < 2 ^ 32
  /\ 0 <= gzh_name_max g < 2 ^ 32 /\ 0 <= gzh_comm_max g < 2 ^ 32
  /\ - 2 ^ 31 <= gzh_text g < 2 ^ 31 /\ - 2 ^ 31 <= gzh_xflags g < 2 ^ 31 /\ - 2 ^ 31 <= gzh_os g < 2 ^ 31
  /\ - 2 ^ 31 <= gzh_hcrc g < 2 ^ 31 /\ - 2 ^ 31 <= gzh_done g < 2 ^ 31
  /\ obuf6 M (hb_x hb) (gzh_extra g) /\ obuf6 M (hb_n hb) (gzh_name g) /\ obuf6 M (hb_c hb) (gzh_comment g).

(** the header's footprint (ZtHrepU.hfp's): the struct and the present buffers *)
Definition obuf_in (p : Z) (o : option (list Z)) (x : Z) : Prop :=
  match o with Some l => p <= x < p + zlength l | None => False end.
Definition hfp6 (H : Z) (hb : hbufs) (g : gz_header) (x : Z) : Prop :=
  H <= x < H + 80 \/ obuf_in (hb_x hb) (gzh_extra g) x \/ obuf_in (hb_n hb) (gzh_name g) x
  \/ obuf_in (hb_c hb) (gzh_comment g) x.

(** a buffer and its max: inflate writes only below the max (C's contract with the caller, dsl.c's sizes) *)
Definition obuf_fit (o : option (list Z)) (mx : Z) : Prop :=
  match o with Some l => mx <= zlength l | None => True end.
(** two present buffers apart (separate malloc blocks at the call site: ZtRepU's arena keys hkey id 1 / 2 / 3) *)
Definition obuf_sep (p : Z) (o : option (list Z)) (q : Z) (o' : option (list Z)) : Prop :=
  match o, o' with Some l, Some l' => sep p (zlength l) q (zlength l') | _, _ => True end.

(** F3 (          , 10-31): a buffer cleared across a step (o present, o' absent) still holds o's bytes at M' *)
Definition oclr (M' : word -> option byte) (p : Z) (o o' : option (list Z)) : Prop :=
  match o' with None => obuf6 M' p o | Some _ => True end.
Definition CLRS (hb : hbufs) (g g' : gz_header) (M' : word -> option byte) : Prop :=
  oclr M' (hb_x hb) (gzh_extra g) (gzh_extra g') /\ oclr M' (hb_n hb) (gzh_name g) (gzh_name g')
  /\ oclr M' (hb_c hb) (gzh_comment g) (gzh_comment g').
(** no buffer cleared from g to g' *)
Definition NOCLR (g g' : gz_header) : Prop :=
  (gzh_extra g' = None -> gzh_extra g = None) /\ (gzh_name g' = None -> gzh_name g = None)
  /\ (gzh_comment g' = None -> gzh_comment g = None).
Lemma CLRS_noclr : forall hb g g' M', NOCLR g g' -> CLRS hb g g' M'.
Proof.
  intros hb g g' M' (Nx & Nn & Nc). unfold CLRS, oclr.
  split; [| split];
    [ destruct (gzh_extra g') eqn:E; [exact I | rewrite (Nx eq_refl); exact I]
    | destruct (gzh_name g') eqn:E; [exact I | rewrite (Nn eq_refl); exact I]
    | destruct (gzh_comment g') eqn:E; [exact I | rewrite (Nc eq_refl); exact I] ].
Qed.
Lemma NOCLR_refl : forall g, NOCLR g g.
Proof. intros g. split; [| split]; intros E; exact E. Qed.
Definition hres_w (r : hres unit) : hw := match r with HRun _ x | HLeave x | HRet _ x => x end.

Section HdCtx.
  Variable v : icv.
  Local Abbreviation sp := (cv_sp v). Local Abbreviation ZP := (cv_ZP v). Local Abbreviation S := (cv_S v).
  Local Abbreviation I0 := (cv_I0 v). Local Abbreviation P0 := (cv_P0 v). Local Abbreviation WB := (cv_WB v).
  Local Abbreviation NI := (cv_NI v). Local Abbreviation NO := (cv_NO v). Local Abbreviation WN := (cv_WN v).
  Local Abbreviation H := (cv_hd v).

  (** the header's footprint apart from everything else the call touches, and the buffers' maxes *)
  Definition hctx6 (hb : hbufs) (g : gz_header) : Prop :=
    (forall x, hfp6 H hb g x ->
       ~ (sp - INF_FRAME - INF_SCRATCH <= x < sp) /\ ~ (S <= x < S + 7176) /\ ~ (ZP <= x < ZP + 112)
       /\ ~ (I0 <= x < I0 + NI) /\ ~ (P0 <= x < P0 + NO) /\ ~ (WB <= x < WB + WN))
    /\ sep H 80 (match gzh_extra g with Some l => hb_x hb | None => H end)
             (match gzh_extra g with Some l => zlength l | None => 0 end)
    /\ sep H 80 (match gzh_name g with Some l => hb_n hb | None => H end)
             (match gzh_name g with Some l => zlength l | None => 0 end)
    /\ sep H 80 (match gzh_comment g with Some l => hb_c hb | None => H end)
             (match gzh_comment g with Some l => zlength l | None => 0 end)
    /\ obuf_fit (gzh_extra g) (gzh_extra_max g) /\ obuf_fit (gzh_name g) (gzh_name_max g)
    /\ obuf_fit (gzh_comment g) (gzh_comm_max g)
    /\ obuf_sep (hb_x hb) (gzh_extra g) (hb_n hb) (gzh_name g) /\ obuf_sep (hb_x hb) (gzh_extra g) (hb_c hb) (gzh_comment g)
    /\ obuf_sep (hb_n hb) (gzh_name g) (hb_c hb) (gzh_comment g).

  (** MFRAME, plus writes inside the header's footprint *)
  Definition MFRAMEH (hb : hbufs) (g : gz_header) (put0 put1 : Z) (M M' : word -> option byte) : Prop :=
    put0 <= put1
    /\ (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word,
          ~ (sp - INF_FRAME - INF_SCRATCH <= bv_unsigned x < sp) -> ~ (S <= bv_unsigned x < S + 7176) ->
          ~ (ZP <= bv_unsigned x < ZP + 112) -> ~ (P0 + put0 <= bv_unsigned x < P0 + put1) ->
          ~ hfp6 H hb g (bv_unsigned x) -> M' x = M x).

  (** arm_post over the header model: the J6U state is the head-erased one (whd w' 0); the header at H holds g' *)
  Definition harm_post (w : iw) (hb : hbufs) (g : gz_header) (M : word -> option byte) (res : hres unit)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    match res with
    | HRun _ (w', g') => pc' = arm6p_pc (is_mode (w_s w')) /\ ENTRY v (whd w' 0) R' M'
                         /\ same_blocks (w_s w) (w_s w') /\ MFRAMEH hb g (ir_put (w_r w)) (ir_put (w_r w')) M M'
                         /\ is_head (w_s w') = H /\ hrep6 M' H hb g' /\ CLRS hb g g' M'
    | HLeave (w', g') => pc' = pc6p_leave /\ loop_post v w SLeave (whd w' 0) R' M'
                         /\ MFRAMEH hb g (ir_put (w_r w)) (ir_put (w_r w')) M M'
                         /\ is_head (w_s w') = H /\ hrep6 M' H hb g' /\ CLRS hb g g' M'
    (* zlib 1.4 (                 ): the machine's record at a return (InflCtx6p.arm_post's note) *)
    | HRet rc (w', g') => pc' = pc6p_ret /\ loop_post v w (SRet rc) (InflCallC.ndfix rc (whd w' 0)) R' M'
                          /\ MFRAMEH hb g (ir_put (w_r w)) (ir_put (w_r w')) M M'
                          /\ is_head (w_s w') = H /\ hrep6 M' H hb g' /\ CLRS hb g g' M'
    end.
End HdCtx.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
(** a header arm (HEAD .. HCRC) with a gz_header at cv_hd v <> 0: the machine against dispatch_h on (whd w H, g) *)
Definition harm_stmt (m : Z) : Prop :=
  forall (v : icv) (w : iw) (R : bvmap 5 word) (M : word -> option byte) (hb : hbufs) (g : gz_header),
    ictx v -> cv_hd v <> 0 -> hctx6 v hb g ->
    is_mode (w_s w) = m ->
    ENTRY v w R M ->
    pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w ->
    hrep6 M (cv_hd v) hb g ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (arm6p_pc m)) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v w hb g M (dispatch_h ivar_16 (cv_flush v) (whd w (cv_hd v), g)) R' M' pc'.
End FXG.
