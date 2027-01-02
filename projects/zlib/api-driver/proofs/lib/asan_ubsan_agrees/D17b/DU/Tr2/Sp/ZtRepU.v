(*                        port of the 11-15 DU module to the r2 DU vocabulary (D17b/DU/Tr2/ArmStmtP for ArmStmtU, D17b.DU.Tr2.LibRepP for LibRepU,
   Tr2.Sp for the sibling zlib statement modules); urelro_cells0 -> prelro_cells0 (same body); statements and names otherwise
   unchanged. Edits: 1 x DslSpec Require LibRepU ArmStmtU; 4 x LibRepU. qualified. *)
(*              (Part D, M4,           ): DRAFT of LibRepU's tables representation [trep] and its footprint [tfp], statement
   level, NO proofs. Unit D proves the laws LibRepU asks (trep_frame / trep_fp / trep_arena / trep_cells / trep_begin /
   trep_t) and             's TREP_GZ (ZdBoundU.deflateBound_stmtU_holds's premise).
   THE design point: [tfp] has no memory argument, so a header's BUFFER addresses cannot be read off the struct's pointer
   cells; and tfp must stay apart from the z_streams, which sit in the same arena (LibRepP.strm_tfp_apart), so "all of
   lib_arena" will not do. So the ghost map HA (existential in librepU) carries them too:
     HA id = Some s           (id > 0)   the gz_header struct of header id (what srep_def's gzh_addr reads);
     HA (hkey id k) = Some p  (k = 1/2/3) its extra / name / comment buffer.
   dsl.c (graded source): statics block PDSL_STATICS (+40: ihdr_rec = gz_header *h; extra, name, comment; emax, nmax, cmax;
   4 padding bytes = 48 bytes); sc_win = the 4th block from the END of the arena chain (dsl_begin grants sc_in, sc_out,
   sc_dict, sc_win in that order; later grants join the head); every header struct and buffer is one dsl_zalloc grant
   (payload at block + 16).
   r3 (          ,        's arm-20 finding): a buffer inflate CLEARED stays represented through the driver view
   (view_rep / view_ranges, appended to trep / trep_ranges), and ihdr_rep's saved pointers follow [hview] (the header's
   buffer where it has one, else the view's); obuf_cells' Some branch gains its list's byte range (unit-d       , for
   TREP_GZ_r2). head_rep, head_ranges, gzh_cells, TREP_GZ_r2 unchanged. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRawU.   (* gz_hdr_cells / gz_strl: TREP_GZ's shape *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require LibRepP ArmStmtP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** *** keys, byte lists, optional buffers *)
Definition hkey (id k : Z) : Z := - (4 * id + k).
Definition zbytes (l : list Z) : cell := CB (length l) (map (fun v => Z_to_bv 8 v) l).
(** a buffer field: None = Z_NULL; Some _ = the address HA files under the key *)
Definition obuf_ptr (HA : Z -> option Z) (key : Z) (o : option (list Z)) (p : Z) : Prop :=
  match o with None => p = 0 | Some _ => HA key = Some p end.
(** its bytes, inside one dsl_zalloc grant of the library arena *)
Definition obuf_cells (m : mem) (LA : list block) (HA : Z -> option Z) (key : Z) (o : option (list Z)) : Prop :=
  match o with
  | None => True
  | Some l => exists p, HA key = Some p /\ LibRepP.in_lib_arena LA p (Z.of_nat (length l)) /\ rw_cells psegs m p [zbytes l]
                      (* r2 (unit-d       ): a non-null pointer, strictly below the top; dsl.c's buffers are small
                         (extra <= 256 bytes, name / comment <= 129) *)
                      /\ 0 < p /\ p + Z.of_nat (length l) < 2^64 /\ Z.of_nat (length l) < 2^16
                      (* r3 (unit-d       ): the model bytes are bytes, so a model 256 is never a machine NUL
                         (true of dsl_cstr / dsl_dup via byte_of, zero inflate buffers, inflate's writes) *)
                      /\ Forall (fun v => 0 <= v < 256) l
  end.
Definition obuf_range (HA : Z -> option Z) (key : Z) (o : option (list Z)) : list (Z * Z) :=
  match o, HA key with Some l, Some p => [(p, Z.of_nat (length l))] | _, _ => [] end.

(** *** a header: the 80-byte gz_header struct at s (zlib.h's fields, DWARF offsets) and its three buffers *)
Definition gzh_cells (m : mem) (HA : Z -> option Z) (id s : Z) (g : gz_header) : Prop :=
  0 < s /\ s mod 8 = 0 /\ s + 2^8 <= 2^64
  /\ exists ex nm cm : Z,
    obuf_ptr HA (hkey id 1) (gzh_extra g) ex /\ obuf_ptr HA (hkey id 2) (gzh_name g) nm
    /\ obuf_ptr HA (hkey id 3) (gzh_comment g) cm
    /\ rw_cells psegs m (s + AddrU.o_gz_header__text) [C4 (Z_to_bv 64 (gzh_text g))]
    /\ rw_cells psegs m (s + AddrU.o_gz_header__time) [C8 (Z_to_bv 64 (gzh_time g))]
    /\ rw_cells psegs m (s + AddrU.o_gz_header__xflags) [C4 (Z_to_bv 64 (gzh_xflags g))]
    /\ rw_cells psegs m (s + AddrU.o_gz_header__os) [C4 (Z_to_bv 64 (gzh_os g))]
    /\ rw_cells psegs m (s + AddrU.o_gz_header__extra) [C8 (Z_to_bv 64 ex)]
    /\ rw_cells psegs m (s + AddrU.o_gz_header__extra_len) [C4 (Z_to_bv 64 (gzh_extra_len g))]
    /\ rw_cells psegs m (s + AddrU.o_gz_header__extra_max) [C4 (Z_to_bv 64 (gzh_extra_max g))]
    /\ rw_cells psegs m (s + AddrU.o_gz_header__name) [C8 (Z_to_bv 64 nm)]
    /\ rw_cells psegs m (s + AddrU.o_gz_header__name_max) [C4 (Z_to_bv 64 (gzh_name_max g))]
    /\ rw_cells psegs m (s + AddrU.o_gz_header__comment) [C8 (Z_to_bv 64 cm)]
    /\ rw_cells psegs m (s + AddrU.o_gz_header__comm_max) [C4 (Z_to_bv 64 (gzh_comm_max g))]
    /\ rw_cells psegs m (s + AddrU.o_gz_header__hcrc) [C4 (Z_to_bv 64 (gzh_hcrc g))]
    /\ rw_cells psegs m (s + AddrU.o_gz_header__done) [C4 (Z_to_bv 64 (gzh_done g))]
    (* extra_len < 2^32 (the uInt cell); deflateBound's `2 + extra_len` wraps mod 2^32 as C's unsigned sum does
       (TREP_GZ_r2) *)
    /\ 0 <= gzh_time g < 2^64 /\ 0 <= gzh_extra_len g < 2^32 /\ 0 <= gzh_extra_max g < 2^32
    /\ 0 <= gzh_name_max g < 2^32 /\ 0 <= gzh_comm_max g < 2^32
    /\ -2^31 <= gzh_text g < 2^31 /\ -2^31 <= gzh_xflags g < 2^31 /\ -2^31 <= gzh_os g < 2^31
    /\ -2^31 <= gzh_hcrc g < 2^31 /\ -2^31 <= gzh_done g < 2^31.

Definition head_rep (m : mem) (LA : list block) (HA : Z -> option Z) (e : Z * gz_header) : Prop :=
  let '(id, g) := e in
  0 < id /\ (exists s, HA id = Some s /\ LibRepP.in_lib_arena LA s (Z.of_N SIZEOF_gz_header) /\ gzh_cells m HA id s g)
  /\ obuf_cells m LA HA (hkey id 1) (gzh_extra g) /\ obuf_cells m LA HA (hkey id 2) (gzh_name g)
  /\ obuf_cells m LA HA (hkey id 3) (gzh_comment g).
Definition head_ranges (HA : Z -> option Z) (e : Z * gz_header) : list (Z * Z) :=
  let '(id, g) := e in
  (match HA id with Some s => [(s, Z.of_N SIZEOF_gz_header)] | None => [] end)
  ++ obuf_range HA (hkey id 1) (gzh_extra g) ++ obuf_range HA (hkey id 2) (gzh_name g)
  ++ obuf_range HA (hkey id 3) (gzh_comment g).

(** *** r3 (              ): CLEARED buffers. inflate clears a header's buffer pointer when the stream lacks the field
    (InflateHead: [gzh_set_extra h None] without FEXTRA; likewise name / comment). The buffer stays allocated: dsl.c's ihdr
    record keeps its address and report_ihdr prints its bytes, and the driver view (DslZlib.zt_ibufs, re-synchronised by
    hd_put_sync's ib_sync, which keeps the old view for a None field) still holds them. So a buffer is represented through
    its header while the header points to it, and through the view once cleared; head_rep / head_ranges are unchanged. *)
Definition cleared (o v : option (list Z)) : option (list Z) := match o with Some _ => None | None => v end.
Definition view_rep (m : mem) (LA : list block) (HA : Z -> option Z) (t : DslZlib.zt) (e : Z * DslZlib.ibufs) : Prop :=
  let '(id, b) := e in
  let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
  obuf_cells m LA HA (hkey id 1) (cleared (gzh_extra g) (DslZlib.ib_extra b))
  /\ obuf_cells m LA HA (hkey id 2) (cleared (gzh_name g) (DslZlib.ib_name b))
  /\ obuf_cells m LA HA (hkey id 3) (cleared (gzh_comment g) (DslZlib.ib_comm b)).
Definition view_ranges (HA : Z -> option Z) (t : DslZlib.zt) (e : Z * DslZlib.ibufs) : list (Z * Z) :=
  let '(id, b) := e in
  let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
  obuf_range HA (hkey id 1) (cleared (gzh_extra g) (DslZlib.ib_extra b))
  ++ obuf_range HA (hkey id 2) (cleared (gzh_name g) (DslZlib.ib_name b))
  ++ obuf_range HA (hkey id 3) (cleared (gzh_comment g) (DslZlib.ib_comm b)).
(** the buffers the driver sees for header [id] (what dsl.c's ihdr record points to): the header's own where it has one,
    else the view's *)
Definition hview (t : DslZlib.zt) (id : Z) : DslZlib.ibufs :=
  DslZlib.ib_sync (DslZlib.ib_lookup (DslZlib.zt_ibufs t) id) (DslZlib.hd_lookup (DslZlib.zt_heads t) id).

(** *** the scratch window *)
Definition sc_win_blk (LA : list block) : option block := nth_error LA (length LA - 4).
Definition win_bytes (t : DslZlib.zt) : list Z :=
  map (fun i => arr_get (DslZlib.zt_win t) (Z.of_nat i)) (seq 0 (N.to_nat DslZlib.SC_WIN)).
Definition win_rep (m : mem) (t : DslZlib.zt) (LA : list block) : Prop :=
  (4 <= length LA)%nat /\ exists b, sc_win_blk LA = Some b /\ blk_size b = 16 + Z.of_N DslZlib.SC_WIN
    /\ rw_cells psegs m (blk_addr b + 16) [zbytes (win_bytes t)].

(** *** ihdr (dsl.c's ihdr_rec at PDSL_STATICS + 40): the most recently accepted inflate header request *)
Definition ihdr_rep (m : mem) (t : DslZlib.zt) (HA : Z -> option Z) : Prop :=
  exists (h e n c emax nmax cmax : Z) (pad : list byte),
    rw_cells psegs m (PDSL_STATICS + 40)
      [C8 (Z_to_bv 64 h); C8 (Z_to_bv 64 e); C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 c);
       C4 (Z_to_bv 64 emax); C4 (Z_to_bv 64 nmax); C4 (Z_to_bv 64 cmax); CB 4 pad]
    /\ length pad = 4%nat
    /\ (if DslZlib.zt_ihdr t =? 0 then h = 0
        else let id := DslZlib.zt_ihdr t in
             let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
             let v := hview t id in   (* r3: the saved pointers survive a clear *)
             In id (map fst (DslZlib.zt_heads t)) /\ HA id = Some h
             /\ obuf_ptr HA (hkey id 1) (DslZlib.ib_extra v) e /\ obuf_ptr HA (hkey id 2) (DslZlib.ib_name v) n
             /\ obuf_ptr HA (hkey id 3) (DslZlib.ib_comm v) c
             /\ emax = gzh_extra_max g /\ nmax = gzh_name_max g /\ cmax = gzh_comm_max g
             (* r3 (              ): report_ihdr reads *_max bytes at the saved pointer, so each buffer the driver sees is
                exactly its cap long (op_inf_header files repeatN em 0; inflate keeps lengths and caps) *)
             /\ (forall l, DslZlib.ib_extra v = Some l -> Z.of_nat (length l) = emax)
             /\ (forall l, DslZlib.ib_name v = Some l -> Z.of_nat (length l) = nmax)
             /\ (forall l, DslZlib.ib_comm v = Some l -> Z.of_nat (length l) = cmax)).

(** *** the footprint: ihdr, the window payload, every header's struct and buffers; a function of (t, LA, HA) only *)
Definition trep_ranges (t : DslZlib.zt) (LA : list block) (HA : Z -> option Z) : list (Z * Z) :=
  (match sc_win_blk LA with Some b => [(blk_addr b + 16, Z.of_N DslZlib.SC_WIN)] | None => [] end)
  (* r3: the cleared buffers, placed BEFORE the headers so a new header still appends at the very end (hd_new) *)
  ++ flat_map (view_ranges HA t) (DslZlib.zt_ibufs t)
  ++ flat_map (head_ranges HA) (DslZlib.zt_heads t).
Definition ranges_apart (rs : list (Z * Z)) : Prop :=
  forall i j a b, i <> j -> nth_error rs i = Some a -> nth_error rs j = Some b ->
    fst a + snd a <= fst b \/ fst b + snd b <= fst a.
Definition tfp (t : DslZlib.zt) (LA : list block) (HA : Z -> option Z) (x : Z) : Prop :=
  LibRepP.ihdr_range x \/ exists r, In r (trep_ranges t LA HA) /\ fst r <= x < fst r + snd r.

(** *** trep *)
Definition trep (m : mem) (t : DslZlib.zt) (LA : list block) (HA : Z -> option Z) : Prop :=
  ihdr_rep m t HA /\ win_rep m t LA
  /\ Forall (head_rep m LA HA) (DslZlib.zt_heads t) /\ NoDup (map fst (DslZlib.zt_heads t))
  (* r2 (unit-d       ): HA's positive keys are exactly header ids (the buffers live at the negative hkey's) *)
  /\ (forall k a, 0 < k -> HA k = Some a -> In k (map fst (DslZlib.zt_heads t)))
  /\ ranges_apart (trep_ranges t LA HA)
  (* the driver's view of an inflate header's buffers (report_ihdr) is the header's own buffer where it has one:
     DslZlib.ib_sync keeps the old view only for a field that is None *)
  /\ (forall id b, In (id, b) (DslZlib.zt_ibufs t) ->
        let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
        (forall l, gzh_extra g = Some l -> DslZlib.ib_extra b = Some l)
        /\ (forall l, gzh_name g = Some l -> DslZlib.ib_name b = Some l)
        /\ (forall l, gzh_comment g = Some l -> DslZlib.ib_comm b = Some l))
  (* r3 (appended, so earlier destruct patterns only gain one trailing name): the cleared buffers' bytes, one view per id *)
  /\ Forall (view_rep m LA HA t) (DslZlib.zt_ibufs t) /\ NoDup (map fst (DslZlib.zt_ibufs t)).

(** *** TREP_GZ, r2: the law deflateBound needs (ZdBoundU.deflateBound_stmtU_holds's premise), restated with unit-d's two
    corrections (      ): a POSITIVE id (the buffers sit at negative keys of HA), and name / comment NUL-terminated
    (only OP_DEF_HEADER headers are, dsl_cstr = bytes ++ [0]; an inflate header's output buffer may hold a truncated
    name without one). The deflate arms get both from the model: every deflate stream's gzhead is 0 or an OP_DEF_HEADER
    header id (ids come from zt_next_hid, from 1). Unit D proves TREP_GZ_r2 for [trep]. *)
Definition TREP_GZ_r2 : Prop :=
  forall m t LA HA id a, trep m t LA HA -> 0 < id -> HA id = Some a ->
    (forall l, gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) id) = Some l -> In 0 l) ->
    (forall l, gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) id) = Some l -> In 0 l) ->
    exists ex xl nm cm hc nbs cbs, ZdRawU.gz_hdr_cells m a ex xl nm nbs cm cbs hc
      /\ (match gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) id) with
          | Some _ => wrap32 (2 + wrap32 (gzh_extra_len (DslZlib.hd_lookup (DslZlib.zt_heads t) id))) | None => 0 end)
         = (if ex =? 0 then 0 else (xl + 2) mod 2^32)
      /\ gz_strlen1 (gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) id)) = ZdRawU.gz_strl nm nbs
      /\ gz_strlen1 (gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) id)) = ZdRawU.gz_strl cm cbs
      /\ (if negb (gzh_hcrc (DslZlib.hd_lookup (DslZlib.zt_heads t) id) =? 0) then 2 else 0) = (if hc =? 0 then 0 else 2).
