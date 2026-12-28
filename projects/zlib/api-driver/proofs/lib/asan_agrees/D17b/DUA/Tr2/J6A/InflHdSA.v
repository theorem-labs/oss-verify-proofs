(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* g-residue (inflate() G6 the header layer, H1's FROZEN INTERFACE,           ,          ; the cut Theorem Labs lane): the
   statements of the header layer's J6A pieces on the dsl ASan image, the twin of           's               and of
   InflHdLoop's hdl_post / hloop_stmt (      's option A: the J6A state head-erased, the record at InflCtx6a r10's
   ca_hd v, which LMEMA's scalars read as state->head; H below is ca_hd v).
   - hbufsA / obufA / hrepA6: the 80-byte gz_header struct at H and its three buffers on s6a_segs (InflHdS's hrep6),
     plus the ASan facts a store into them reads: the struct's shadow zero, each present buffer addressable (asan_win);
   - hfpA6 / hctxA: the record's footprint, apart from every range the call writes or reads, off the scratch ranges,
     below the callees' stack (so its shadow is below theirs), with the buffers' fits and separations (hctx6), and
     in the footprint RNG with its shadow (IAFP's twin for the record);
   - MFRAMEAH: InflCtx6a.MFRAMEA plus the record's footprint;
   - harm_postA / harm_stmtA m: a header arm (HEAD .. HCRC) with ca_hd v <> 0 against InflateHead.dispatch_h on
     (whd w H, g). pinvc reads is_head = 0, so the J6A state is head-erased; the post erases the head again
     (whd w' 0) and states the record at H after the step (hrepA6 M' H hb g') and CLRSA (a buffer the step cleared
     keeps its bytes);
   - hdl_postA / hloop_stmtA: the loop with the record (InflHdLoop's), the frame over the final record.
   Who proves what: H2 / H3 prove harm_stmtA for their arms; H1's loop proves hloop_stmtA from InflCtx6a.arm_stmtA
   (the non-header modes, which hold at any ca_hd; the record is outside their MFRAMEA) and harm_stmtA (the header
   modes); H4 composes the whole call from hloop_stmtA. Statements only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** the header's three buffers: their addresses (the struct's pointer cells hold them while the field is Some) *)
Record hbufsA : Type := HBA { hba_x : Z; hba_n : Z; hba_c : Z }.

(** a pointer cell's value: the buffer's address, or Z_NULL for an absent field *)
Definition optrA (p : Z) (o : option (list Z)) : Z := match o with Some _ => p | None => 0 end.

(** a buffer's bytes on s6a_segs, client memory above the image, addressable (asan_win) when not empty *)
Definition obufA (M : word -> option byte) (p : Z) (o : option (list Z)) : Prop :=
  match o with
  | None => True
  | Some l => 0 < p /\ p + zlength l < 2 ^ 63 /\ zlength l < 2 ^ 16 /\ AddrA.img_hi <= p /\ amem_rng p (zlength l)
              /\ Forall (fun b => 0 <= b < 256) l
              /\ cells s6a_segs M p 1 1 (zlength l) (fun i => nth (Z.to_nat i) l 0)
              /\ mapped M p (zlength l)
              /\ (0 < zlength l -> Callee6a.asan_win M p (zlength l))
              (* r2 (              , YES g-residue       , FIT                 ): the bytes are addressable; asan_win
                 only says the shadow window is writable. COMMENT / NAME store into the buffer with an inline check,
                 EXTRA through __asan_memcpy, whose contract asks shz *)
              /\ (0 < zlength l -> shz s6a_segs M p (zlength l))
  end.

(** the 80-byte gz_header struct at H (InflHdS.hrep6's fields, offsets and ranges), its shadow zero, and its buffers *)
Definition hrepA6 (M : word -> option byte) (H : Z) (hb : hbufsA) (g : gz_header) : Prop :=
  0 < H /\ H mod 8 = 0 /\ H + 80 < 2 ^ 63 /\ AddrA.img_hi <= H /\ amem_rng H 80 /\ mapped M H 80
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

(** the record's footprint (InflHdS.hfp6): the struct and the present buffers *)
Definition obuf_inA (p : Z) (o : option (list Z)) (x : Z) : Prop :=
  match o with Some l => p <= x < p + zlength l | None => False end.
Definition hfpA6 (H : Z) (hb : hbufsA) (g : gz_header) (x : Z) : Prop :=
  H <= x < H + 80 \/ obuf_inA (hba_x hb) (gzh_extra g) x \/ obuf_inA (hba_n hb) (gzh_name g) x
  \/ obuf_inA (hba_c hb) (gzh_comment g) x.

(** a buffer and its max (inflate writes only below the max); two present buffers apart (InflHdS's) *)
Definition obuf_fitA (o : option (list Z)) (mx : Z) : Prop :=
  match o with Some l => mx <= zlength l | None => True end.
Definition obuf_sepA (p : Z) (o : option (list Z)) (q : Z) (o' : option (list Z)) : Prop :=
  match o, o' with Some l, Some l' => sep p (zlength l) q (zlength l') | _, _ => True end.

(** a present buffer in the footprint, with its shadow (the output's facts, CalleeF6a.win_shad_rng) *)
Definition obuf_rngA (RNG : footprint) (p : Z) (o : option (list Z)) : Prop :=
  match o with
  | Some l => 0 < zlength l -> rng RNG p (zlength l) /\ CalleeF6a.win_shad_rng RNG p (zlength l)
  | None => True
  end.

(** r2: a present buffer's shadow bytes off a range list (hctxA keeps them off the scratch ranges, as r1 the struct's) *)
Definition obuf_shA (F : list (Z * Z)) (p : Z) (o : option (list Z)) : Prop :=
  match o with
  | Some l => disj_franges F (shadow_of p) (Z.of_nat (nshz p (zlength l)))
  | None => True
  end.

(** InflHdS's F3: a buffer cleared across a step (o present, o' absent) still holds o's bytes at M' *)
Definition oclrA (M' : word -> option byte) (p : Z) (o o' : option (list Z)) : Prop :=
  match o' with None => obufA M' p o | Some _ => True end.
Definition CLRSA (hb : hbufsA) (g g' : gz_header) (M' : word -> option byte) : Prop :=
  oclrA M' (hba_x hb) (gzh_extra g) (gzh_extra g') /\ oclrA M' (hba_n hb) (gzh_name g) (gzh_name g')
  /\ oclrA M' (hba_c hb) (gzh_comment g) (gzh_comment g').

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section HdCtx.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation S := (ca_S v).
  Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).
  Local Abbreviation H := (ca_hd v).

  (** the record's place: apart from everything the call touches, off the scratch ranges, below the callees' stack;
      the struct apart from its buffers, the buffers' fits and separations (hctx6); the record in RNG *)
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
    (* r1 (                 , H1; FIT                 , YES                    ): the struct's shadow off the scratch
       ranges, which an arm's MFRAMEA lets change; hrepA6's shz0 reads it *)
    /\ disj_franges (ca_SCR v) (shadow_of H) (Z.of_nat (nshz H 80))
    (* r2 (              ): the buffers' shadow off the scratch ranges too, so obufA's shz survives a plain arm *)
    /\ obuf_shA (ca_SCR v) (hba_x hb) (gzh_extra g) /\ obuf_shA (ca_SCR v) (hba_n hb) (gzh_name g)
    /\ obuf_shA (ca_SCR v) (hba_c hb) (gzh_comment g).

  (** MFRAMEA, plus writes inside the record's footprint *)
  Definition MFRAMEAH (hb : hbufsA) (g : gz_header) (put0 put1 : Z) (M M' : word -> option byte) : Prop :=
    put0 <= put1
    /\ (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word,
          ~ (FA <= bv_unsigned x < sp) -> ~ (NF + 32 <= bv_unsigned x < NF + 36) -> ~ (CS <= bv_unsigned x < CSP)
          -> ~ (shadow_of CS <= bv_unsigned x < shadow_of CS + Z.of_nat (nshz CS IA_CSTK))
          -> ~ (S <= bv_unsigned x < S + 7176) -> ~ (ZP <= bv_unsigned x < ZP + 112)
          -> ~ (P0 + put0 <= bv_unsigned x < P0 + put1) -> ~ hfpA6 H hb g (bv_unsigned x)
          -> scr_keepA v (bv_unsigned x) -> M' x = M x).

  (** arm_postA over the header model: the J6A state is the head-erased one (whd w' 0); the head stays H; the record
      at H holds g'; a buffer the step cleared still holds the bytes it had at the step's start *)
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

  (** the loop's post with the record (InflHdLoop.hdl_post): loopA_post on the head-erased state; the head stays H;
      the record g' at H, its buffers kept or cleared and its caps unchanged (ZiHdKept.hrel) *)
  Definition hdl_postA (w0 : iw) (hb : hbufsA) (g0 : gz_header) (stop : istop) (x' : hw)
             (R' : bvmap 5 word) (M' : word -> option byte) : Prop :=
    loop_postA v w0 stop (whd (fst x') 0) R' M' /\ is_head (w_s (fst x')) = H /\ hrepA6 M' H hb (snd x')
    /\ ZiHdKept.hrel g0 (snd x').
End HdCtx.

(** ** The statements *)
Section Stmts.
  (** a header arm (HEAD .. HCRC) with the record at ca_hd v <> 0: the machine against dispatch_h on
      (whd w (ca_hd v), g) *)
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

  (** the loop with the record at ca_hd v <> 0 (InflHdLoop.hloop_stmt); the frame is over the final record snd x' *)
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
