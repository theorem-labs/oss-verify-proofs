(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflCtx6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Record hbufsA : Type := HBA { hba_x : Z; hba_n : Z; hba_c : Z }.

Definition optrA (p : Z) (o : option (list Z)) : Z := match o with Some _ => p | None => 0 end.

Definition obufA (M : word -> option byte) (p : Z) (o : option (list Z)) : Prop :=
  match o with
  | None => True
  | Some l => 0 < p /\ p + zlength l < 2 ^ 63 /\ zlength l < 2 ^ 16 /\ AddrAS.img_hi <= p /\ amem_rng p (zlength l)
              /\ Forall (fun b => 0 <= b < 256) l
              /\ cells s6a_segs M p 1 1 (zlength l) (fun i => nth (Z.to_nat i) l 0)
              /\ mapped M p (zlength l)
              /\ (0 < zlength l -> Callee6a.asan_win M p (zlength l))

              /\ (0 < zlength l -> shz s6a_segs M p (zlength l))
  end.

Definition hrepA6 (M : word -> option byte) (H : Z) (hb : hbufsA) (g : gz_header) : Prop :=
  0 < H /\ H mod 8 = 0 /\ H + 80 < 2 ^ 63 /\ AddrAS.img_hi <= H /\ amem_rng H 80 /\ mapped M H 80
  /\ shz0 s6a_segs M H 80
  /\ cell s6a_segs M (H + 0) 4 (gzh_text g) /\ cell s6a_segs M (H + 8) 8 (gzh_time g)
  /\ cell s6a_segs M (H + 16) 4 (gzh_xflags g) /\ cell s6a_segs M (H + 20) 4 (gzh_os g)
  /\ cell s6a_segs M (H + 24) 8 (optrA (hba_x hb) (gzh_extra g)) /\ cell s6a_segs M (H + 32) 4 (gzh_extra_len g)
  /\ cell s6a_segs M (H + 36) 4 (gzh_extra_max g) /\ cell s6a_segs M (H + 40) 8 (optrA (hba_n hb) (gzh_name g))
  /\ cell s6a_segs M (H + 48) 4 (gzh_name_max g) /\ cell s6a_segs M (H + 56) 8 (optrA (hba_c hb) (gzh_comment g))
  /\ cell s6a_segs M (H + 64) 4 (gzh_comm_max g) /\ cell s6a_segs M (H + 68) 4 (gzh_hcrc g)
  /\ cell s6a_segs M (H + 72) 4 (gzh_done g)
  /\ 0 <= gzh_time g < 2 ^ 64 /\ 0 <= gzh_extra_len g < 2 ^ 32 /\ 0 <= gzh_extra_max g < 2 ^ 32
  /\ 0 <= gzh_name_max g < 2 ^ 32 /\ 0 <= gzh_comm_max g < 2 ^ 32
  /\ - 2 ^ 31 <= gzh_text g < 2 ^ 31 /\ - 2 ^ 31 <= gzh_xflags g < 2 ^ 31 /\ - 2 ^ 31 <= gzh_os g < 2 ^ 31
  /\ - 2 ^ 31 <= gzh_hcrc g < 2 ^ 31 /\ - 2 ^ 31 <= gzh_done g < 2 ^ 31
  /\ obufA M (hba_x hb) (gzh_extra g) /\ obufA M (hba_n hb) (gzh_name g) /\ obufA M (hba_c hb) (gzh_comment g).

Definition obuf_inA (p : Z) (o : option (list Z)) (x : Z) : Prop :=
  match o with Some l => p <= x < p + zlength l | None => False end.
Definition hfpA6 (H : Z) (hb : hbufsA) (g : gz_header) (x : Z) : Prop :=
  H <= x < H + 80 \/ obuf_inA (hba_x hb) (gzh_extra g) x \/ obuf_inA (hba_n hb) (gzh_name g) x
  \/ obuf_inA (hba_c hb) (gzh_comment g) x.

Definition obuf_fitA (o : option (list Z)) (mx : Z) : Prop :=
  match o with Some l => mx <= zlength l | None => True end.
Definition obuf_sepA (p : Z) (o : option (list Z)) (q : Z) (o' : option (list Z)) : Prop :=
  match o, o' with Some l, Some l' => sep p (zlength l) q (zlength l') | _, _ => True end.

Definition obuf_rngA (RNG : footprint) (p : Z) (o : option (list Z)) : Prop :=
  match o with
  | Some l => 0 < zlength l -> rng RNG p (zlength l) /\ CalleeF6a.win_shad_rng RNG p (zlength l)
  | None => True
  end.

Definition obuf_shA (F : list (Z * Z)) (p : Z) (o : option (list Z)) : Prop :=
  match o with
  | Some l => disj_franges F (shadow_of p) (Z.of_nat (nshz p (zlength l)))
  | None => True
  end.

Definition oclrA (M' : word -> option byte) (p : Z) (o o' : option (list Z)) : Prop :=
  match o' with None => obufA M' p o | Some _ => True end.
Definition CLRSA (hb : hbufsA) (g g' : gz_header) (M' : word -> option byte) : Prop :=
  oclrA M' (hba_x hb) (gzh_extra g) (gzh_extra g') /\ oclrA M' (hba_n hb) (gzh_name g) (gzh_name g')
  /\ oclrA M' (hba_c hb) (gzh_comment g) (gzh_comment g').

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section HdCtx.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation S := (ca_S v).
  Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).
  Local Abbreviation H := (ca_hd v).

  Definition hctxA (RNG : footprint) (hb : hbufsA) (g : gz_header) : Prop :=
    (forall x, hfpA6 H hb g x ->
       ~ (FA <= x < sp) /\ ~ (NF <= x < NF + IA_NFR) /\ ~ (CS <= x < CSP) /\ ~ (S <= x < S + 7176)
       /\ ~ (ZP <= x < ZP + 112) /\ ~ (I0 <= x < I0 + NI) /\ ~ (P0 <= x < P0 + NO) /\ ~ (WB <= x < WB + WN)
       /\ ~ in_franges (ca_SCR v) x /\ x + 8 <= CS)
    /\ sep H 80 (match gzh_extra g with Some l => hba_x hb | None => H end)
             (match gzh_extra g with Some l => zlength l | None => 0 end)
    /\ sep H 80 (match gzh_name g with Some l => hba_n hb | None => H end)
             (match gzh_name g with Some l => zlength l | None => 0 end)
    /\ sep H 80 (match gzh_comment g with Some l => hba_c hb | None => H end)
             (match gzh_comment g with Some l => zlength l | None => 0 end)
    /\ obuf_fitA (gzh_extra g) (gzh_extra_max g) /\ obuf_fitA (gzh_name g) (gzh_name_max g)
    /\ obuf_fitA (gzh_comment g) (gzh_comm_max g)
    /\ obuf_sepA (hba_x hb) (gzh_extra g) (hba_n hb) (gzh_name g)
    /\ obuf_sepA (hba_x hb) (gzh_extra g) (hba_c hb) (gzh_comment g)
    /\ obuf_sepA (hba_n hb) (gzh_name g) (hba_c hb) (gzh_comment g)
    /\ rng RNG H 80 /\ rng RNG (shadow_of H) (Z.of_nat (nshz H 80))
    /\ obuf_rngA RNG (hba_x hb) (gzh_extra g) /\ obuf_rngA RNG (hba_n hb) (gzh_name g)
    /\ obuf_rngA RNG (hba_c hb) (gzh_comment g)

    /\ disj_franges (ca_SCR v) (shadow_of H) (Z.of_nat (nshz H 80))

    /\ obuf_shA (ca_SCR v) (hba_x hb) (gzh_extra g) /\ obuf_shA (ca_SCR v) (hba_n hb) (gzh_name g)
    /\ obuf_shA (ca_SCR v) (hba_c hb) (gzh_comment g).

  Definition MFRAMEAH (hb : hbufsA) (g : gz_header) (put0 put1 : Z) (M M' : word -> option byte) : Prop :=
    put0 <= put1
    /\ (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word,
          ~ (FA <= bv_unsigned x < sp) -> ~ (NF + 32 <= bv_unsigned x < NF + 36) -> ~ (CS <= bv_unsigned x < CSP)
          -> ~ (shadow_of CS <= bv_unsigned x < shadow_of CS + Z.of_nat (nshz CS IA_CSTK))
          -> ~ (S <= bv_unsigned x < S + 7176) -> ~ (ZP <= bv_unsigned x < ZP + 112)
          -> ~ (P0 + put0 <= bv_unsigned x < P0 + put1) -> ~ hfpA6 H hb g (bv_unsigned x)
          -> scr_keepA v (bv_unsigned x) -> M' x = M x).

  Definition harm_postA (w : iw) (hb : hbufsA) (g : gz_header) (M : word -> option byte) (res : hres unit)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    match res with
    | HRun _ (w', g') => pc' = pca_arm (is_mode (w_s w')) /\ ENTRYA v (whd w' 0) R' M'
                         /\ same_blocksA (w_s w) (w_s w') /\ MFRAMEAH hb g (ir_put (w_r w)) (ir_put (w_r w')) M M'
                         /\ is_head (w_s w') = H /\ hrepA6 M' H hb g' /\ CLRSA hb g g' M'
    | HLeave (w', g') => pc' = pca_leave /\ loop_postA v w SLeave (whd w' 0) R' M'
                         /\ MFRAMEAH hb g (ir_put (w_r w)) (ir_put (w_r w')) M M'
                         /\ is_head (w_s w') = H /\ hrepA6 M' H hb g' /\ CLRSA hb g g' M'
    | HRet rc (w', g') => pc' = pca_ret /\ loop_postA v w (SRet rc) (whd w' 0) R' M'
                          /\ MFRAMEAH hb g (ir_put (w_r w)) (ir_put (w_r w')) M M'
                          /\ is_head (w_s w') = H /\ hrepA6 M' H hb g' /\ CLRSA hb g g' M'
    end.

  Definition hdl_postA (w0 : iw) (hb : hbufsA) (g0 : gz_header) (stop : istop) (x' : hw)
             (R' : bvmap 5 word) (M' : word -> option byte) : Prop :=
    loop_postA v w0 stop (whd (fst x') 0) R' M' /\ is_head (w_s (fst x')) = H /\ hrepA6 M' H hb (snd x')
    /\ ZiHdKept.hrel g0 (snd x').
End HdCtx.

Section Stmts.

  Definition harm_stmtA (m : Z) : Prop :=
    forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte) (hb : hbufsA)
           (g : gz_header),
      ictxA v -> IAFP v RNG -> ca_hd v <> 0 -> hctxA v RNG hb g ->
      is_mode (w_s w) = m ->
      ENTRYA v w R M ->
      pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
      hrepA6 M (ca_hd v) hb g ->
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ harm_postA v w hb g M (dispatch_h ivar_16 (ca_flush v) (whd w (ca_hd v), g)) R' M' pc'.

  Definition hloop_stmtA : Prop :=
    forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte) (hb : hbufsA)
           (g : gz_header),
      ictxA v -> IAFP v RNG -> ca_hd v <> 0 -> hctxA v RNG hb g -> ZiHdKept.hfit g ->
      ENTRYA v w R M ->
      pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
      hrepA6 M (ca_hd v) hb g ->
      let '(stop, x') := inf_loop_h ivar_16 (ca_flush v) (whd w (ca_hd v), g) in
      exists R' M',
        mstepsF s6a_segs RNG (mkst R (zw (pca_arm (is_mode (w_s w)))) M s6a_rom)
          (mkst R' (zw (stop_pcA stop)) M' s6a_rom)
        /\ hdl_postA v w hb g stop x' R' M'
        /\ MFRAMEAH v hb (snd x') (ir_put (w_r w)) (ir_put (w_r (fst x'))) M M'.
End Stmts.
End FXG.
